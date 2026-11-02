#include "lifecycle.hpp"

static constexpr btree_bench::Trace traces[] = {
    {"split-midpoint", 0, UINT64_C(65492), UINT64_C(1871097266968468404), UINT64_C(4021128135791660756)},
    {"append-interleaved", 1, UINT64_C(65492), UINT64_C(17057495818344470964), UINT64_C(16534931982325165780)},
    {"append-equal-keys", 2, UINT64_C(65492), UINT64_C(7703024363082650548), UINT64_C(17986803415607873236)},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return btree_bench::exercise(symbol, settings, traces, false);
}
