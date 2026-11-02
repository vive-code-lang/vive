#include "region.hpp"

namespace {
constexpr queue_bench::History<5> histories[] = {
    {"spare", {256, 512, 128, 128, 0}, UINT64_C(1510883631023128960)},
    {"contiguous-one", {256, 256, 0, 1, 0}, UINT64_C(9846587409256874113)},
    {"wrapped-one", {256, 256, 128, 1, 0}, UINT64_C(9846587409256874113)},
    {"quarter-head-half", {256, 256, 64, 128, 0}, UINT64_C(1788710704096084224)},
    {"quarter-tail-half", {256, 256, 192, 128, 0}, UINT64_C(1788710704096084224)},
    {"large-growth", {256, 256, 128, 515, 0}, UINT64_C(5848634307431170691)},
    {"cycle-ends", {256, 256, 128, 0, 129}, UINT64_C(14871231440994336896)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
