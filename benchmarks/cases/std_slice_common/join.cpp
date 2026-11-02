#include "historical.cpp"
extern "C" bool slice_clock_elapsed(Word reset, Word *result);
extern "C" bool vive_join_region(Word n, Word width, Word gap, Word *result) {
    if (n == UINT64_MAX) return slice_clock_elapsed(width, result);
    return vive_measure_join(n,width,gap,result);
}
