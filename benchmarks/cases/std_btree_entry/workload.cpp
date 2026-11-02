#include "lifecycle.hpp"

// Expected outputs come from core/bench/ordered-entry/measure.py's independent model.
static constexpr btree_bench::Trace traces[] = {
    {"permuted-three-quarter-occupied", 2, UINT64_C(0), UINT64_C(13024131424634362816), UINT64_C(18050209858390637056)},
    {"ascending-three-quarter-vacant", 1, UINT64_C(0), UINT64_C(16014619962640576584), UINT64_C(8789534588547823168)},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return btree_bench::exercise(symbol, settings, traces, true);
}
