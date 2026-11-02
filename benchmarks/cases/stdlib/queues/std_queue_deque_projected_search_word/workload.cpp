#include "region.hpp"

namespace {
constexpr queue_bench::History<4> histories[] = {
    {"comparator-straight", {128, 0, 512, 0}, UINT64_C(15251338209055277312)},
    {"comparator-wrapped", {128, 32, 512, 0}, UINT64_C(15251338209055277312)},
    {"projection-straight", {128, 0, 512, 1}, UINT64_C(9677850745422322176)},
    {"projection-wrapped", {128, 32, 512, 1}, UINT64_C(9677850745422322176)},
    {"partition-straight", {128, 0, 512, 2}, UINT64_C(3982493756285124608)},
    {"partition-wrapped", {128, 32, 512, 2}, UINT64_C(3982493756285124608)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
