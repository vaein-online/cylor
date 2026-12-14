// libpq and Unix sockets for the protected backend. Values cross as text.
// No SQL text, signing or history logic here.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <libpq-fe.h>
#include <errno.h>
#include <poll.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

static lean_obj_res failure(const char *message) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

static lean_obj_res ok(void) {
    return lean_io_result_mk_ok(lean_box(0));
}

/* PostgreSQL */

typedef struct {
    PGconn *conn;
    uint32_t notices;
} session;

static void session_finalize(void *p) {
    session *s = p;
    if (s->conn) PQfinish(s->conn);
    free(s);
}

static void session_foreach(void *p, b_lean_obj_arg f) {
    (void)p;
    (void)f;
}

static lean_external_class *session_class(void) {
    static lean_external_class *class = NULL;
    if (!class) class = lean_register_external_class(session_finalize, session_foreach);
    return class;
}

// Every notice counts, whatever its level. A commit that comes with one is not trusted.
static void on_notice(void *arg, const PGresult *result) {
    (void)result;
    ((session *)arg)->notices++;
}

// SQLSTATE and the first line of the message. Never the connection string.
static lean_obj_res pg_failure(PGconn *conn, const PGresult *result) {
    const char *state = result ? PQresultErrorField(result, PG_DIAG_SQLSTATE) : NULL;
    const char *text = result ? PQresultErrorField(result, PG_DIAG_MESSAGE_PRIMARY) : NULL;
    if (!text) text = PQerrorMessage(conn);
    char message[512];
    snprintf(message, sizeof message, "postgres %s: %s", state ? state : "-----", text ? text : "");
    for (char *c = message; *c; c++)
        if (*c == '\n' || *c == '\r') { *c = 0; break; }
    return failure(message);
}

LEAN_EXPORT lean_obj_res cylor_pg_connect(b_lean_obj_arg conninfo, lean_obj_arg world) {
    (void)world;
    session *s = malloc(sizeof *s);
    if (!s) return failure("out of memory");
    s->conn = PQconnectdb(lean_string_cstr(conninfo));
    s->notices = 0;
    if (!s->conn) {
        free(s);
        return failure("out of memory");
    }
    if (PQstatus(s->conn) != CONNECTION_OK) {
        lean_obj_res error = pg_failure(s->conn, NULL);
        PQfinish(s->conn);
        free(s);
        return error;
    }
    PQsetNoticeReceiver(s->conn, on_notice, s);
    return lean_io_result_mk_ok(lean_alloc_external(session_class(), s));
}

LEAN_EXPORT lean_obj_res cylor_pg_close(b_lean_obj_arg conn, lean_obj_arg world) {
    (void)world;
    session *s = lean_get_external_data(conn);
    if (s->conn) PQfinish(s->conn);
    s->conn = NULL;
    return ok();
}

// The number of notices since the last call.
LEAN_EXPORT lean_obj_res cylor_pg_notices(b_lean_obj_arg conn, lean_obj_arg world) {
    (void)world;
    session *s = lean_get_external_data(conn);
    uint32_t count = s->notices;
    s->notices = 0;
    return lean_io_result_mk_ok(lean_box_uint32(count));
}

static lean_object *some(lean_object *value) {
    lean_object *o = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(o, 0, value);
    return o;
}

// One statement with text parameters. A parameter of `none` is NULL. The
// answer is the command tag and the rows, each cell text or `none` for NULL.
LEAN_EXPORT lean_obj_res cylor_pg_exec(b_lean_obj_arg conn, b_lean_obj_arg sql,
                                       b_lean_obj_arg params, lean_obj_arg world) {
    (void)world;
    session *s = lean_get_external_data(conn);
    if (!s->conn) return failure("postgres: closed connection");
    size_t count = lean_array_size(params);
    if (count > 64) return failure("postgres: too many parameters");
    const char *values[64];
    for (size_t i = 0; i < count; i++) {
        lean_object *p = lean_array_get_core(params, i);
        values[i] = lean_is_scalar(p) ? NULL : lean_string_cstr(lean_ctor_get(p, 0));
    }
    PGresult *r = PQexecParams(s->conn, lean_string_cstr(sql), (int)count, NULL, values, NULL, NULL, 0);
    ExecStatusType status = r ? PQresultStatus(r) : PGRES_FATAL_ERROR;
    if (status != PGRES_TUPLES_OK && status != PGRES_COMMAND_OK) {
        lean_obj_res error = pg_failure(s->conn, r);
        if (r) PQclear(r);
        return error;
    }
    int rows = PQntuples(r), columns = PQnfields(r);
    lean_object *table = lean_mk_empty_array();
    for (int i = 0; i < rows; i++) {
        lean_object *row = lean_mk_empty_array();
        for (int j = 0; j < columns; j++) {
            lean_object *cell = lean_box(0);
            if (!PQgetisnull(r, i, j)) {
                const char *text = PQgetvalue(r, i, j);
                for (const char *c = text; *c; c++)
                    if ((unsigned char)*c >= 0x80) {
                        lean_dec(row);
                        lean_dec(table);
                        PQclear(r);
                        return failure("postgres: a result is not ASCII");
                    }
                cell = some(lean_mk_string(text));
            }
            row = lean_array_push(row, cell);
        }
        table = lean_array_push(table, row);
    }
    lean_object *answer = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(answer, 0, lean_mk_string(PQcmdStatus(r)));
    lean_ctor_set(answer, 1, table);
    PQclear(r);
    return lean_io_result_mk_ok(answer);
}

/* Unix sockets: one request line and one reply line per connection. */

// The whole request and the whole reply each get this long. A peer that
// sends or reads a byte now and then cannot hold the service longer.
#define EXCHANGE_MS 10000

static int64_t now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

// Wait for the connection until `deadline`. Zero when the time is up.
static int ready(int fd, short events, int64_t deadline) {
    for (;;) {
        int64_t left = deadline - now_ms();
        if (left <= 0) return 0;
        struct pollfd p = { .fd = fd, .events = events };
        int n = poll(&p, 1, (int)left);
        if (n > 0) return 1;
        if (n == 0 || errno != EINTR) return 0;
    }
}

// A socket file that nobody answers is left from an earlier run and is replaced.
LEAN_EXPORT lean_obj_res cylor_sock_listen(b_lean_obj_arg path, uint32_t mode, lean_obj_arg world) {
    (void)world;
    const char *name = lean_string_cstr(path);
    struct sockaddr_un address = { .sun_family = AF_UNIX };
    if (strlen(name) >= sizeof address.sun_path) return failure("socket path too long");
    strcpy(address.sun_path, name);
    struct stat st;
    if (lstat(name, &st) == 0) {
        if (!S_ISSOCK(st.st_mode)) return failure("socket path holds another file");
        int probe = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
        if (probe == -1) return failure("cannot create socket");
        int answered = connect(probe, (struct sockaddr *)&address, sizeof address) == 0;
        close(probe);
        if (answered) return failure("another service answers on this socket");
        if (unlink(name) != 0) return failure("cannot remove stale socket");
    }
    int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd == -1) return failure("cannot create socket");
    // Nobody may connect between bind and chmod.
    mode_t before = umask(0177);
    int bound = bind(fd, (struct sockaddr *)&address, sizeof address);
    umask(before);
    if (bound != 0 || chmod(name, (mode_t)mode) != 0 || listen(fd, 16) != 0) {
        close(fd);
        return failure("cannot listen on socket");
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

// Wait on two listeners. The answer is the accepted connection, plus 2^31
// when it came from the second listener.
LEAN_EXPORT lean_obj_res cylor_sock_accept(uint32_t first, uint32_t second, lean_obj_arg world) {
    (void)world;
    struct pollfd fds[2] = { { .fd = (int)first, .events = POLLIN }, { .fd = (int)second, .events = POLLIN } };
    for (;;) {
        if (poll(fds, 2, -1) < 0) {
            if (errno == EINTR) continue;
            return failure("cannot wait for a connection");
        }
        // The control socket goes first, so a queue of clients cannot delay a stop.
        int which = (fds[1].revents & POLLIN) ? 1 : (fds[0].revents & POLLIN) ? 0 : -1;
        if (which == -1) return failure("listener failed");
        int fd = accept4(fds[which].fd, NULL, NULL, SOCK_CLOEXEC);
        if (fd == -1) {
            if (errno == EINTR || errno == ECONNABORTED) continue;
            return failure("cannot accept a connection");
        }
        return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd | (which ? 0x80000000u : 0)));
    }
}

// The user id of the process at the other end.
LEAN_EXPORT lean_obj_res cylor_sock_peer(uint32_t fd, lean_obj_arg world) {
    (void)world;
    struct ucred peer;
    socklen_t size = sizeof peer;
    if (getsockopt((int)fd, SOL_SOCKET, SO_PEERCRED, &peer, &size) != 0)
        return failure("cannot read peer credentials");
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)peer.uid));
}

LEAN_EXPORT lean_obj_res cylor_sock_uid(lean_obj_arg world) {
    (void)world;
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)geteuid()));
}

// One line of printable ASCII, without its newline. Anything after the
// newline, a longer line, an early end or a line that takes too long is
// an error. Every byte before the newline is checked, a zero byte too.
LEAN_EXPORT lean_obj_res cylor_sock_line(uint32_t fd, uint32_t limit, lean_obj_arg world) {
    (void)world;
    char *buffer = malloc((size_t)limit + 1);
    if (!buffer) return failure("out of memory");
    int64_t deadline = now_ms() + EXCHANGE_MS;
    size_t used = 0, length = 0;
    for (;;) {
        if (used == limit) {
            free(buffer);
            return failure("request too long");
        }
        if (!ready((int)fd, POLLIN, deadline)) {
            free(buffer);
            return failure("request took too long");
        }
        ssize_t n = recv((int)fd, buffer + used, limit - used, MSG_DONTWAIT);
        if (n < 0 && (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)) continue;
        if (n <= 0) {
            free(buffer);
            return failure("request ended early");
        }
        char *end = memchr(buffer + used, '\n', (size_t)n);
        used += (size_t)n;
        if (!end) continue;
        if (end != buffer + used - 1) {
            free(buffer);
            return failure("one request per connection");
        }
        length = (size_t)(end - buffer);
        break;
    }
    for (size_t i = 0; i < length; i++) {
        unsigned char c = (unsigned char)buffer[i];
        if (c < 0x20 || c > 0x7e) {
            free(buffer);
            return failure("request is not printable ASCII");
        }
    }
    buffer[length] = 0;
    lean_object *line = lean_mk_string(buffer);
    free(buffer);
    return lean_io_result_mk_ok(line);
}

LEAN_EXPORT lean_obj_res cylor_sock_send(uint32_t fd, b_lean_obj_arg text, lean_obj_arg world) {
    (void)world;
    const char *p = lean_string_cstr(text);
    size_t left = strlen(p);
    int64_t deadline = now_ms() + EXCHANGE_MS;
    while (left) {
        if (!ready((int)fd, POLLOUT, deadline)) return failure("reply took too long");
        ssize_t n = send((int)fd, p, left, MSG_NOSIGNAL | MSG_DONTWAIT);
        if (n < 0 && (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)) continue;
        if (n <= 0) return failure("cannot send reply");
        p += n;
        left -= (size_t)n;
    }
    return ok();
}

LEAN_EXPORT lean_obj_res cylor_sock_close(uint32_t fd, lean_obj_arg world) {
    (void)world;
    close((int)fd);
    return ok();
}
