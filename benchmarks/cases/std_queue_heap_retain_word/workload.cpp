#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"build-drop", {256, 0}, UINT64_C(676881127600)},
    {"keep-all", {256, 1}, UINT64_C(676881127600)},
    {"remove-all", {256, 2}, UINT64_C(0)},
    {"keep-half", {256, 3}, UINT64_C(676881123376)},
    {"remove-sparse", {256, 4}, UINT64_C(676881127468)},
    {"keep-sparse", {256, 5}, UINT64_C(549468202756)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
