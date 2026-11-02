#include "lifecycle.hpp"

// Expected outputs come from core/bench/btree-into/measure.py's independent model.
static constexpr btree_bench::Trace traces[] = {
    {"quarter-drain-and-drop", 8, UINT64_C(231), UINT64_C(1636828387146590974), UINT64_C(9497272230996726394)},
    {"prune-refill-and-mixed-drain", 11, UINT64_C(231), UINT64_C(10316945417289789315), UINT64_C(8193433219625259983)},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return btree_bench::exercise(symbol, settings, traces, false);
}
