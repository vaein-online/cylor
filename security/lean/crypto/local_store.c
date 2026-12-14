// Linux file operations for the research store. The lock is on the directory,
// so replacing "current" does not release it. No signing or history logic here.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

static lean_obj_res failure(const char *message) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

static lean_obj_res ok(void) {
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res cylor_local_lock(b_lean_obj_arg path, uint8_t create, lean_obj_arg world) {
    (void)world;
    const char *dir = lean_string_cstr(path);
    if (create && mkdir(dir, 0700) != 0)
        return failure("cannot create new store directory");
    int flags = O_DIRECTORY | O_RDONLY | O_NOFOLLOW | O_CLOEXEC;
    int fd = open(dir, flags);
    if (fd == -1)
        return failure("cannot open existing store directory");
    if (flock(fd, LOCK_EX | LOCK_NB) != 0) {
        close(fd);
        return failure("cannot lock store");
    }
    // Also finish any directory sync interrupted after a successful rename.
    int parent = openat(fd, "..", flags);
    int synced = parent != -1 && fsync(parent) == 0 && fsync(fd) == 0;
    if (parent != -1) close(parent);
    if (!synced) {
        close(fd);
        return failure("cannot sync store directory");
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res cylor_local_close(uint32_t dir, lean_obj_arg world) {
    (void)world;
    return close((int)dir) == 0 ? ok() : failure("cannot close store");
}

// Read through the same locked directory as the writes. An alias to a
// different store's image would give two owners with unrelated locks.
LEAN_EXPORT lean_obj_res cylor_local_read(uint32_t dir, lean_obj_arg world) {
    (void)world;
    int fd = openat(dir, "current", O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC);
    if (fd == -1)
        return failure("cannot open current store image");
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_nlink != 1 || st.st_size < 0) {
        close(fd);
        return failure("expected a regular, unshared current store image");
    }
    size_t size = (size_t)st.st_size;
    lean_object *bytes = lean_alloc_sarray(1, size, size);
    size_t used = 0;
    while (used < size) {
        ssize_t n = read(fd, lean_sarray_cptr(bytes) + used, size - used);
        if (n <= 0) break;
        used += n;
    }
    if (close(fd) != 0 || used != size) {
        lean_dec(bytes);
        return failure("cannot read current store image");
    }
    return lean_io_result_mk_ok(bytes);
}

LEAN_EXPORT lean_obj_res cylor_local_stage(uint32_t dir, b_lean_obj_arg bytes, lean_obj_arg world) {
    (void)world;
    // Discard any interrupted stage. Never follow or truncate another file.
    if (unlinkat(dir, "pending", 0) != 0 && errno != ENOENT)
        return failure("cannot discard pending image");
    int fd = openat(dir, "pending", O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
    if (fd == -1)
        return failure("cannot stage store image");
    const uint8_t *p = lean_sarray_cptr(bytes);
    size_t left = lean_sarray_size(bytes);
    while (left) {
        ssize_t n = write(fd, p, left);
        if (n <= 0) {
            close(fd);
            return failure("cannot write store image");
        }
        left -= n;
        p += n;
    }
    int synced = fsync(fd) == 0;
    if (close(fd) != 0 || !synced)
        return failure("cannot sync store image");
    return ok();
}

LEAN_EXPORT lean_obj_res cylor_local_install(uint32_t dir, lean_obj_arg world) {
    (void)world;
    if (renameat(dir, "pending", dir, "current") != 0 || fsync(dir) != 0)
        return failure("store commit uncertain, reopen");
    return ok();
}
