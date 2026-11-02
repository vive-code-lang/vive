#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"straight-build", {256, 0}, UINT64_C(13905523088227252839)},
    {"wrapped-build", {256, 1}, UINT64_C(10397873609980759655)},
    {"straight-half", {256, 2}, UINT64_C(15646257356680297895)},
    {"wrapped-half", {256, 3}, UINT64_C(15700710795930112423)},
    {"wrapped-clear", {256, 4}, UINT64_C(231)},
    {"truncate-refill", {256, 5}, UINT64_C(13995589837997477351)},
    {"clear-refill", {256, 6}, UINT64_C(3696444770781509991)},
    {"already-fit", {256, 7}, UINT64_C(10397873609980759655)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
