#include "lifecycle.hpp"

static constexpr btree_bench::Trace traces[] = {
    {"borrowed-endpoint", 0, UINT64_C(7), UINT64_C(12131738545244923794), UINT64_C(4103856326581257603)},
    {"owning-cursor", 1, UINT64_C(7), UINT64_C(12131738545244923794), UINT64_C(4103856326581257603)},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return btree_bench::exercise(symbol, settings, traces, false);
}
