#include <cstddef>
#include <cstdint>
#include <cstring>
#include <openssl/evp.h>

extern "C" bool benchmark_seed(const uint8_t *name, size_t size, uint8_t *output) {
    static constexpr uint8_t ns[16] = {0xc9,0x4a,0xcb,0xfa,0xdd,0x53,0x40,0xd0,0x97,0xf3,0x29,0xce,0x16,0xc3,0x33,0xfc};
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    if (!ctx) return false;
    uint8_t digest[EVP_MAX_MD_SIZE];
    unsigned length;
    bool ok = EVP_DigestInit_ex(ctx, EVP_sha1(), nullptr) && EVP_DigestUpdate(ctx, ns, sizeof ns)
        && EVP_DigestUpdate(ctx, name, size) && EVP_DigestFinal_ex(ctx, digest, &length) && length == 20;
    EVP_MD_CTX_free(ctx);
    if (!ok) return false;
    digest[6] = (digest[6] & 15) | 0x50;
    digest[8] = (digest[8] & 63) | 0x80;
    std::memcpy(output, digest, 16);
    return true;
}
