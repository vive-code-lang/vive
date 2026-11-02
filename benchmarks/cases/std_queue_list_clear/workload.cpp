#include "region.hpp"

namespace {
constexpr queue_bench::History<3> histories[] = {
    {"sequential", {255, 0, 0}, UINT64_C(8416)},
    {"mixed-holes-refill", {255, 1, 1}, UINT64_C(12127676679289447814)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
