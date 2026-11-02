#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"build-drop", {128, 0}, UINT64_C(7)},
    {"shared-forward", {128, 1}, UINT64_C(14581727460709539655)},
    {"shared-repeated", {128, 2}, UINT64_C(13675963695233627143)},
    {"shared-alternating", {128, 3}, UINT64_C(13014614926304179207)},
    {"consuming", {128, 4}, UINT64_C(4537024789387917127)},
    {"partial-drop", {128, 5}, UINT64_C(1860923923336098775)},
    {"partial-finish", {128, 6}, UINT64_C(10318434122519267655)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
