#include "lifecycle.hpp"

// Expected outputs come from core/bench/btree-relations/measure.py's independent model.
static constexpr btree_bench::Trace traces[] = {
    {"interleaved-equal-cardinality-disjoint", 3, UINT64_C(9888810597007), UINT64_C(54893886380719), UINT64_C(369929416866703)},
    {"small-left-subset", 7, UINT64_C(9888810597007), UINT64_C(33797757107104), UINT64_C(195534748204819)},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return btree_bench::exercise(symbol, settings, traces, false);
}
