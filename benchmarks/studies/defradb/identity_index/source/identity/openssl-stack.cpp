#include <cstddef>
#include <cstdint>
#include <cstring>
#include <openssl/sha.h>

extern "C" bool benchmark_seed(const std::uint8_t *name, std::size_t size, std::uint8_t *output) {
    static constexpr std::uint8_t namespace_id[16] = {
        0xc9,0x4a,0xcb,0xfa,0xdd,0x53,0x40,0xd0,0x97,0xf3,0x29,0xce,0x16,0xc3,0x33,0xfc
    };
    SHA_CTX state;
    unsigned char digest[SHA_DIGEST_LENGTH];
    if (!SHA1_Init(&state) || !SHA1_Update(&state, namespace_id, sizeof namespace_id) ||
        !SHA1_Update(&state, name, size) || !SHA1_Final(digest, &state)) return false;
    digest[6] = (digest[6] & 15) | 0x50;
    digest[8] = (digest[8] & 63) | 0x80;
    std::memcpy(output, digest, 16);
    return true;
}
