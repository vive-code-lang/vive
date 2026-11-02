#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"head-zero", {256, 0}, UINT64_C(9201328740939034970)},
    {"head-quarter", {256, 1}, UINT64_C(16466625780015001946)},
    {"head-half", {256, 2}, UINT64_C(18155917188977602906)},
    {"head-three-quarters", {256, 3}, UINT64_C(14662786276057231706)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
