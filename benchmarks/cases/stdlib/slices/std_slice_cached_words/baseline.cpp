#define vive_sort_case historical_cached
#include "historical.cpp"
#undef vive_sort_case
extern "C" bool slice_clock_elapsed(std::uint64_t, std::uint64_t *);
extern "C" bool vive_cached_case(std::uint64_t n, std::uint64_t cut, std::uint64_t reverse,
                                  std::uint64_t shape, std::uint64_t *digest) {
    if (n == UINT64_MAX) return slice_clock_elapsed(cut, digest);
    return historical_cached(n, cut, reverse, shape, digest);
}
