#include "lifecycle.hpp"

// Expected outputs come from core/bench/borrowed-tree/measure.py's independent model.
static constexpr btree_bench::Trace traces[] = {
    {"permuted-three-quarter-hits", 2, UINT64_C(0), UINT64_C(13426948504364810348), UINT64_C(1388860837115299680)},
    {"permuted-quarter-hits", 7, UINT64_C(0), UINT64_C(13053026788347695980), UINT64_C(6918172829396754272)},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return btree_bench::exercise(symbol, settings, traces, true);
}
