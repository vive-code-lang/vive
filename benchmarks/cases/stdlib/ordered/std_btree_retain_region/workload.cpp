#include "region.hpp"

namespace {
constexpr queue_bench::History<3> histories[] = {
    {"map-keep", {1024, 255, 0}, UINT64_C(6281541894433828864)},
    {"map-remove", {1024, 0, 0}, UINT64_C(5838274298999201792)},
    {"map-half", {1024, 85, 0}, UINT64_C(2039481290151389184)},
    {"set-keep", {1024, 255, 1}, UINT64_C(6711859050503462912)},
    {"set-remove", {1024, 0, 1}, UINT64_C(16825424735687925760)},
    {"set-half", {1024, 85, 1}, UINT64_C(13456094975121035264)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
