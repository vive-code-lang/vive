#include "lifecycle.hpp"

static constexpr btree_bench::Trace traces[] = {
    {"clear-and-refill-four", 0, UINT64_C(273947751), UINT64_C(293515447), UINT64_C(430489319)},
    {"clear-reuse-and-refill-four", 1, UINT64_C(273947751), UINT64_C(293515447), UINT64_C(430489319)},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return btree_bench::exercise(symbol, settings, traces, false);
}
