/* Link this test with the real adapter and a fake EVP_Q_digest, without
   libcrypto. A success status alone must never expose a partial digest. */
#include <lean/lean.h>
#include <openssl/evp.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res cylor_sha512(b_lean_obj_arg, lean_obj_arg);
extern lean_obj_res cylor_sha3_512(b_lean_obj_arg, lean_obj_arg);

static int status;
static size_t length;

int EVP_Q_digest(OSSL_LIB_CTX *ctx, const char *name, const char *props,
                 const void *data, size_t size, unsigned char *out, size_t *len) {
    (void)ctx; (void)name; (void)props; (void)data; (void)size;
    memset(out, 0, 64);
    *len = length;
    return status;
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *input = lean_alloc_sarray(1, 0, 0);
    const struct { int status; size_t length; bool ok; } cases[] = {
        {0, 64, false}, {1, 63, false}, {1, 65, false}, {1, 64, true}
    };
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        status = cases[i].status;
        length = cases[i].length;
        lean_object *a = cylor_sha512(input, lean_io_mk_world());
        lean_object *b = cylor_sha3_512(input, lean_io_mk_world());
        if (lean_io_result_is_ok(a) != cases[i].ok || lean_io_result_is_ok(b) != cases[i].ok)
            return 1;
        lean_dec(a);
        lean_dec(b);
    }
    lean_dec(input);
    return 0;
}
