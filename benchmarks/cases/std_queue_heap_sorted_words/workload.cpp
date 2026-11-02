#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"permuted", {256, 0}, UINT64_C(13227684725546561408)},
    {"ascending", {256, 1}, UINT64_C(13227684725546561408)},
    {"descending", {256, 2}, UINT64_C(13227684725546561408)},
    {"duplicate-ranks", {256, 3}, UINT64_C(18256125573532127240)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
