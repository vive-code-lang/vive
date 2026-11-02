#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"head-zero", {256, 0}, UINT64_C(10029742444602423424)},
    {"head-quarter", {256, 1}, UINT64_C(12232687357762633856)},
    {"head-half", {256, 2}, UINT64_C(1379245141344741504)},
    {"head-three-quarters", {256, 3}, UINT64_C(7703485406915620992)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
