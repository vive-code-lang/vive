#define OWNED
#include "historical.cpp"

extern "C" bool bench_extend_frame(uint8_t *out, size_t bytes, uint64_t n, uint64_t cap,
                                   uint64_t first, uint64_t end, uint64_t *result) {
    if (n > cap || first > end || end > n) return false;
    return vive_within(reinterpret_cast<uint64_t *>(out), bytes, n, cap, first, end, result);
}
