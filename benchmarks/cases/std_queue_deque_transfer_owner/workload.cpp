#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"one-queue", {256, 0}, UINT64_C(16451185479642770247)},
    {"two-queues", {256, 1}, UINT64_C(2268928991172351815)},
    {"append-fit", {256, 2}, UINT64_C(7644489143242489671)},
    {"append-grow", {256, 3}, UINT64_C(7644489143242489671)},
    {"append-skew", {256, 4}, UINT64_C(13584122810989522503)},
    {"split-middle", {256, 5}, UINT64_C(16490554137477219143)},
    {"split-zero", {256, 6}, UINT64_C(11088435802593139527)},
    {"split-end", {256, 7}, UINT64_C(16451185479642770247)},
    {"reserve-refill", {256, 8}, UINT64_C(18301337971671985863)},
    {"grow-from-empty", {256, 9}, UINT64_C(16451185479642770247)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
