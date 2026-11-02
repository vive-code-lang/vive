#include "region.hpp"

namespace {
constexpr queue_bench::History<7> histories[] = {
    {"whole", {256, 256, 85, 0, 256, 0, 256}, UINT64_C(1622505393878780466)},
    {"prefix", {256, 256, 85, 0, 64, 0, 0}, UINT64_C(10063143656081626676)},
    {"suffix", {256, 256, 85, 192, 256, 1, 0}, UINT64_C(4654199003053171572)},
    {"near-front", {256, 256, 85, 32, 96, 0, 0}, UINT64_C(15990225701854144532)},
    {"near-back", {256, 256, 85, 160, 224, 1, 0}, UINT64_C(2658731742829357940)},
    {"partial-alternating", {256, 256, 85, 64, 192, 2, 32}, UINT64_C(9394434465071784116)},
    {"empty", {256, 256, 85, 128, 128, 0, 1}, UINT64_C(10312358516882440466)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
