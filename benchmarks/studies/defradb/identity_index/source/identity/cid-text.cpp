#include <cstddef>
#include <cstdint>

extern "C" bool vive_cid_text(const uint8_t *frame, size_t n, uint8_t *out, size_t cap, uint64_t *written) {
    if (n > 86 || cap < 1 + (8*n+4)/5) return false;
    constexpr char alphabet[] = "abcdefghijklmnopqrstuvwxyz234567";
    size_t pos = 0, dest = 1;
    out[0] = 'b';
    while (n - pos >= 5) {
        const uint64_t group = uint64_t(frame[pos]) << 32 | uint64_t(frame[pos+1]) << 24 |
            uint64_t(frame[pos+2]) << 16 | uint64_t(frame[pos+3]) << 8 | frame[pos+4];
        for (unsigned j = 0; j < 8; ++j) out[dest+j] = alphabet[(group >> (35-5*j)) & 31];
        pos += 5;
        dest += 8;
    }
    uint32_t buffer = 0;
    unsigned bits = 0;
    for (; pos < n; ++pos) {
        buffer = (buffer << 8) | frame[pos];
        bits += 8;
        while (bits >= 5) {
            bits -= 5;
            out[dest++] = alphabet[(buffer >> bits) & 31];
        }
    }
    if (bits) out[dest++] = alphabet[(buffer << (5-bits)) & 31];
    *written = dest;
    return true;
}
