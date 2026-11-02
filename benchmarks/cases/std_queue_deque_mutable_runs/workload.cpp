#include "region.hpp"

namespace {
constexpr queue_bench::History<4> histories[] = {
    {"straight-forward-dense", {256, 0, 1, 0}, UINT64_C(7936497302732308743)},
    {"straight-forward-stride17", {256, 0, 17, 0}, UINT64_C(5578820567525551503)},
    {"straight-reverse-dense", {256, 0, 1, 1}, UINT64_C(7936497302732308743)},
    {"straight-reverse-stride17", {256, 0, 17, 1}, UINT64_C(5578820567525551503)},
    {"wrapped-forward-dense", {256, 1, 1, 0}, UINT64_C(14785355813486717191)},
    {"wrapped-forward-stride17", {256, 1, 17, 0}, UINT64_C(2509780991404939599)},
    {"wrapped-reverse-dense", {256, 1, 1, 1}, UINT64_C(14785355813486717191)},
    {"wrapped-reverse-stride17", {256, 1, 17, 1}, UINT64_C(2509780991404939599)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
