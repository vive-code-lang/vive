#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"permuted", {256, 0}, UINT64_C(5139618516318236416)},
    {"ascending", {256, 1}, UINT64_C(5139618516318236416)},
    {"descending", {256, 2}, UINT64_C(5139618516318236416)},
    {"duplicate-ranks", {256, 3}, UINT64_C(16516583440146316544)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
