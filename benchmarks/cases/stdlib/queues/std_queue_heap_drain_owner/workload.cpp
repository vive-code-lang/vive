#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"build-drop", {256, 0}, UINT64_C(487)},
    {"front", {256, 1}, UINT64_C(10786608984832807271)},
    {"back", {256, 2}, UINT64_C(11719412766237901159)},
    {"alternating", {256, 3}, UINT64_C(282194845641828711)},
    {"drop-full", {256, 4}, UINT64_C(231)},
    {"drop-prefix", {256, 5}, UINT64_C(8697260677546154863)},
    {"drop-half", {256, 6}, UINT64_C(15439769799289582887)},
    {"reuse", {256, 7}, UINT64_C(282194845641828839)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
