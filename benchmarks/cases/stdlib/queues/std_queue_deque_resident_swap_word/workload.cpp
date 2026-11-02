#include "region.hpp"

namespace {
constexpr queue_bench::History<4> histories[] = {
    {"straight-full-ends", {256, 0, 0, 0}, UINT64_C(987069719880825771)},
    {"straight-full-self", {256, 0, 1, 0}, UINT64_C(223470703413837707)},
    {"straight-full-adjacent", {256, 0, 2, 0}, UINT64_C(15393862491318696875)},
    {"straight-full-refused", {256, 0, 3, 0}, UINT64_C(16046585428935737229)},
    {"wrapped-full-ends", {256, 128, 0, 0}, UINT64_C(585639393166350219)},
    {"wrapped-full-self", {256, 128, 1, 0}, UINT64_C(9027843718204745611)},
    {"wrapped-full-adjacent", {256, 128, 2, 0}, UINT64_C(13929864830523799435)},
    {"wrapped-full-refused", {256, 128, 3, 0}, UINT64_C(6404214370017093517)},
    {"wrapped-spare-ends", {256, 128, 0, 256}, UINT64_C(585639393166350219)},
    {"wrapped-spare-self", {256, 128, 1, 256}, UINT64_C(9027843718204745611)},
    {"wrapped-spare-adjacent", {256, 128, 2, 256}, UINT64_C(13929864830523799435)},
    {"wrapped-spare-refused", {256, 128, 3, 256}, UINT64_C(6404214370017093517)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
