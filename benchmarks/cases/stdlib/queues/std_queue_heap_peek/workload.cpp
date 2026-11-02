#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"inspect", {256, 0}, UINT64_C(1684490317948307687)},
    {"lower-rank", {256, 1}, UINT64_C(14673864574764253663)},
    {"raise-rank", {256, 2}, UINT64_C(16268191405517868007)},
    {"alternate-pop", {256, 3}, UINT64_C(9368805868176489065)},
    {"pop", {256, 4}, UINT64_C(9009291857666041575)},
    {"build-drop", {256, 5}, UINT64_C(15655995736924628967)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
