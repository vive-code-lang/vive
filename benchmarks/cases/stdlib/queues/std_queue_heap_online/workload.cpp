#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"growing", {256, 0}, UINT64_C(11856412633253292860)},
    {"reserved", {256, 1}, UINT64_C(11856412633253292860)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
