#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"build-pop", {256, 0}, UINT64_C(16247363893509851751)},
    {"borrowed-scan", {256, 1}, UINT64_C(8690665301029863367)},
    {"clear", {256, 2}, UINT64_C(231)},
    {"clear-refill", {256, 3}, UINT64_C(6038285576064108903)},
    {"reserve", {256, 4}, UINT64_C(18138945514133621223)},
    {"reserve-exact", {256, 5}, UINT64_C(18138945514133621223)},
    {"reserve-zero", {256, 6}, UINT64_C(16247363893509851751)},
    {"empty-scan-refill", {256, 7}, UINT64_C(7637094930709849671)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
