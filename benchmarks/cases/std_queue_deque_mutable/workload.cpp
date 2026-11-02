#include "region.hpp"

namespace {
constexpr queue_bench::History<4> histories[] = {
    {"straight-front", {256, 0, 0, 0}, UINT64_C(7936497302732308743)},
    {"straight-back", {256, 0, 0, 1}, UINT64_C(15734121946687721735)},
    {"straight-alternating", {256, 0, 0, 2}, UINT64_C(1647629531954424071)},
    {"wrapped-front", {256, 1, 0, 0}, UINT64_C(3576245643756054791)},
    {"wrapped-interior-back", {256, 1, 1, 1}, UINT64_C(16987507428148201671)},
    {"wrapped-interior-alternating", {256, 1, 1, 2}, UINT64_C(12129861817537230023)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
