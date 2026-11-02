#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"equal-halves", {512, 0}, UINT64_C(2418766429682834040)},
    {"small-donor", {512, 1}, UINT64_C(2418766429682834040)},
    {"small-receiver", {512, 2}, UINT64_C(2418766429682834040)},
    {"reserved-small-receiver", {512, 3}, UINT64_C(2418766429682834040)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
