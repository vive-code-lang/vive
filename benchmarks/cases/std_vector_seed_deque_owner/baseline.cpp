#define OWNED
#define RING
#include "historical.cpp"

extern "C" bool bench_resize_frame(uint8_t *out, size_t bytes, uint64_t n, uint64_t cap,
                                   uint64_t pivot, uint64_t target, uint64_t stop, uint64_t method, uint64_t *result) {
    if (cap > SIZE_MAX / sizeof(uint64_t)) return false;
    return vive_resize(reinterpret_cast<uint64_t *>(out), bytes, n, cap, pivot, target, stop, method, result);
}
