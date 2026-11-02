#include "region.hpp"

namespace {
constexpr queue_bench::History<3> histories[] = {
    {"keep-all", {256, 0, UINT64_MAX}, UINT64_C(11937766375581358080)},
    {"extract-half", {256, 85, UINT64_MAX}, UINT64_C(3015533674897475584)},
    {"extract-all", {256, 255, UINT64_MAX}, UINT64_C(11937766375581358080)},
    {"stop-eight", {256, 85, 8}, UINT64_C(11094656810411742992)},
    {"one-of-eight", {256, 1, UINT64_MAX}, UINT64_C(9659349101243889664)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
