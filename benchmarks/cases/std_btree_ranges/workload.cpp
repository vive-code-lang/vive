#include "lifecycle.hpp"

// Expected outputs come from core/bench/btree-set-ranges/measure.py's independent model.
static constexpr btree_bench::Trace traces[] = {
    {"16-key-double-ended-windows", 3, UINT64_C(7), UINT64_C(4876031191406591279), UINT64_C(11040449087868488039)},
    {"full-double-ended-range", 4, UINT64_C(7), UINT64_C(8110363010678164239), UINT64_C(6064141104570635335)},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return btree_bench::exercise(symbol, settings, traces, false);
}
