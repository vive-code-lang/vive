#include "historical.cpp"
extern "C" bool slice_clock_elapsed(uint64_t, uint64_t *);
extern "C" bool vive_typed_copy(const uint8_t *input, size_t, uint8_t *output, size_t,
                                 uint64_t n, uint64_t capacity, uint64_t m, uint64_t,
                                 uint64_t count, uint64_t first, uint64_t, uint64_t *result) {
    if (n == UINT64_MAX) return slice_clock_elapsed(capacity, result);
    stock_copy_worker(COPY_KIND, reinterpret_cast<const uint64_t *>(input),
                      reinterpret_cast<uint64_t *>(output), n, m, first, count);
    *result = n*4 + 1;
    return true;
}
