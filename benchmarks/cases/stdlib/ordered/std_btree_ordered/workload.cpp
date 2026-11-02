#include "lifecycle.hpp"

// Expected outputs come from core/bench/ordered/measure.py's independent model.
static constexpr btree_bench::Trace traces[] = {
    {"permuted-mutable-ranges-and-removal", 2, UINT64_C(0), UINT64_C(5295771892371204798), UINT64_C(13750227771652383296)},
    {"ascending-duplicates-and-removal", 1, UINT64_C(0), UINT64_C(13222413676967595804), UINT64_C(2125681995467660256)},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return btree_bench::exercise(symbol, settings, traces, true);
}
