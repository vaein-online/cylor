#include <lean/lean.h>
#include <openssl/evp.h>

_Static_assert(EVP_MAX_MD_SIZE >= 64, "OpenSSL digest buffer too small");

static lean_obj_res digest(b_lean_obj_arg input, const char *name) {
    lean_object *out = lean_alloc_sarray(1, 64, EVP_MAX_MD_SIZE);
    size_t len = 0;
    int status = EVP_Q_digest(NULL, name, NULL,
                              lean_sarray_cptr(input), lean_sarray_size(input),
                              lean_sarray_cptr(out), &len);
    if (status == 1 && len == 64)
        return lean_io_result_mk_ok(out);
    lean_dec(out);
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("OpenSSL digest failed or returned the wrong length")));
}

LEAN_EXPORT lean_obj_res cylor_sha512(b_lean_obj_arg input, lean_obj_arg world) {
    (void)world;
    return digest(input, "SHA-512");
}

LEAN_EXPORT lean_obj_res cylor_sha3_512(b_lean_obj_arg input, lean_obj_arg world) {
    (void)world;
    return digest(input, "SHA3-512");
}
