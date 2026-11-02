#include "cost.cpp"

extern "C" bool vive_bench_std_btree_retain_region(word n, word mask, word kind, word *result) {
    return kind ? vive_measure_set(n, mask, 0, result) : vive_measure_map(n, mask, 0, result);
}
