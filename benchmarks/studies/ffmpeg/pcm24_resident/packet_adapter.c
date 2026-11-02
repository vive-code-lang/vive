/* The checked FFmpeg binding admits only disjoint ranges and an independent result. */
#include "values.h"

extern bool CONVERT(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);

static bool packet(const uint8_t *src, size_t n, uint8_t *dst, size_t cap,
                   uint64_t mode, uint64_t *written) {
    if (!vv_byte_range_valid(written, sizeof *written) ||
        !vv_byte_range_valid(src, n) || !vv_byte_range_valid(dst, cap) ||
        vv_byte_ranges_overlap(src, n, dst, cap) ||
        vv_byte_ranges_overlap(src, n, written, sizeof *written) ||
        vv_byte_ranges_overlap(dst, cap, written, sizeof *written)) return false;
    if (n == 0) { *written = 0; return true; }
    return CONVERT(src, n, dst, cap, mode, written);
}

bool vive_decode_s24be(const uint8_t *src, size_t n, uint8_t *dst, size_t cap, uint64_t *written) {
    return packet(src, n, dst, cap, 4, written);
}

bool vive_encode_s24be(const uint8_t *src, size_t n, uint8_t *dst, size_t cap, uint64_t *written) {
    return packet(src, n, dst, cap, 5, written);
}
