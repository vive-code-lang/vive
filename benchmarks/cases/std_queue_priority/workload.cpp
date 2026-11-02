#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<4> histories[] = {
    {"sort-distinct", {256, 255, 0, 0}, UINT64_C(2692498014597951489)},
    {"sort-duplicate", {256, 7, 0, 0}, UINT64_C(7878679439525319681)},
    {"select-first", {256, 7, 1, 0}, UINT64_C(32673)},
    {"select-middle", {256, 31, 1, 128}, UINT64_C(32689)},
    {"select-last", {256, 7, 1, 255}, UINT64_C(32680)},
    {"projected-hit", {256, 31, 2, 13}, UINT64_C(11598089760941180289)},
    {"projected-miss", {256, 31, 2, 63}, UINT64_C(2518180088259027456)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
