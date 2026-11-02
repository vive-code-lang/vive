#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"short-prefix", {256, 0}, UINT64_C(781690206908906894)},
    {"short-suffix", {256, 1}, UINT64_C(6757627607121231246)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
