#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"permuted", {256, 0}, UINT64_C(14574655117678840440)},
    {"ascending", {256, 1}, UINT64_C(14574655117678840440)},
    {"descending", {256, 2}, UINT64_C(14574655117678840440)},
    {"duplicate-ranks", {256, 3}, UINT64_C(17623212412395560066)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
