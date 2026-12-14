/* Cross-check of the model's XMSS against the RFC 8391 authors' reference code.
 *
 *   reference_check DIR COUNT
 *
 * DIR holds NNN.pk, NNN.msg, NNN.sig for NNN = 000 .. COUNT-1 (written by
 * `check.py --dump DIR`, or `test_profile256.py --dump DIR` for 32-byte digests)
 * and 000.seed = SK_SEED || SK_PRF || PUB_SEED of key 000. The digest size
 * follows from the XMSS identifier in 000.pk.
 *
 * 1. Every triple must verify with the reference verifier, and must stop
 *    verifying after one bit of the signature is flipped.
 * 2. From 000.seed the reference key generation must give the same public key,
 *    and the reference signer must give the same signature, byte for byte.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "params.h"
#include "xmss.h"
#include "xmss_core.h"

static unsigned char *slurp(const char *dir, int k, const char *ext, size_t *len)
{
    char path[4096];
    snprintf(path, sizeof path, "%s/%03d.%s", dir, k, ext);
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    *len = (size_t)ftell(f);
    rewind(f);
    unsigned char *buf = malloc(*len + 1);
    if (fread(buf, 1, *len, f) != *len) { perror(path); exit(2); }
    fclose(f);
    return buf;
}

int main(int argc, char **argv)
{
    if (argc != 3) { fprintf(stderr, "usage: %s DIR COUNT\n", argv[0]); return 2; }
    const char *dir = argv[1];
    int count = atoi(argv[2]), bad = 0;

    for (int k = 0; k < count; k++) {
        size_t pklen, mlen, siglen;
        unsigned char *pk = slurp(dir, k, "pk", &pklen);
        unsigned char *msg = slurp(dir, k, "msg", &mlen);
        unsigned char *sig = slurp(dir, k, "sig", &siglen);
        unsigned char *sm = malloc(siglen + mlen), *out = malloc(siglen + mlen);
        unsigned long long outlen = 0;
        memcpy(sm, sig, siglen);
        memcpy(sm + siglen, msg, mlen);
        int good = xmss_sign_open(out, &outlen, sm, siglen + mlen, pk) == 0
                   && outlen == mlen && memcmp(out, msg, mlen) == 0;
        sm[4 + (k * 131) % (siglen - 4)] ^= 0x10;
        int forged = xmss_sign_open(out, &outlen, sm, siglen + mlen, pk) == 0;
        if (!good || forged) { printf("FAIL  triple %03d\n", k); bad++; }
        free(pk); free(msg); free(sig); free(sm); free(out);
    }
    printf("%s  reference verifier accepts %d of %d XMSS signatures, rejects each altered one\n",
           bad ? "FAIL" : "PASS", count - bad, count);

    size_t seedlen, pklen, mlen, siglen;
    unsigned char *seed = slurp(dir, 0, "seed", &seedlen);
    unsigned char *pk0 = slurp(dir, 0, "pk", &pklen);
    unsigned char *msg = slurp(dir, 0, "msg", &mlen);
    unsigned char *sig = slurp(dir, 0, "sig", &siglen);
    xmss_params params;
    uint32_t oid = ((uint32_t)pk0[0] << 24) | (pk0[1] << 16) | (pk0[2] << 8) | pk0[3];
    if (xmss_parse_oid(&params, oid) != 0 || seedlen != 3 * params.n) {
        printf("FAIL  seed or oid\n");
        return 1;
    }
    unsigned char pk[2 * 64];
    unsigned char *sk = malloc(params.sk_bytes), *sm = malloc(params.sig_bytes + mlen);
    unsigned long long smlen = 0;
    xmssmt_core_seed_keypair(&params, pk, sk, seed);
    int same_pk = pklen == 4 + 2 * params.n && memcmp(pk, pk0 + 4, 2 * params.n) == 0;
    xmss_core_sign(&params, sk, sm, &smlen, msg, mlen);
    int same_sig = siglen == params.sig_bytes && memcmp(sm, sig, siglen) == 0;
    printf("%s  reference key generation gives the model's public key (oid %u)\n",
           same_pk ? "PASS" : "FAIL", oid);
    printf("%s  reference signer gives the model's signature, byte for byte\n",
           same_sig ? "PASS" : "FAIL");
    return (bad || !same_pk || !same_sig) ? 1 : 0;
}
