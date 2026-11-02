#include "region.hpp"

namespace {
constexpr queue_bench::History<3> histories[] = {
    {"index-straight", {128, 0, 64}, UINT64_C(5027310356465870500)},
    {"index-wrapped", {128, 1, 64}, UINT64_C(5027310356465870500)},
    {"empty-straight", {128, 2, 64}, UINT64_C(15741347991859750336)},
    {"empty-wrapped", {128, 3, 64}, UINT64_C(15741347991859750336)},
    {"singleton-straight", {128, 4, 64}, UINT64_C(5027310356465870500)},
    {"singleton-wrapped", {128, 5, 64}, UINT64_C(5027310356465870500)},
    {"cross-run-straight", {128, 6, 64}, UINT64_C(9629188390693058491)},
    {"cross-run-wrapped", {128, 7, 64}, UINT64_C(9629188390693058491)},
    {"interior-front-straight", {128, 8, 64}, UINT64_C(14369105893957237752)},
    {"interior-front-wrapped", {128, 9, 64}, UINT64_C(14369105893957237752)},
    {"interior-back-straight", {128, 10, 64}, UINT64_C(12960649082485441528)},
    {"interior-back-wrapped", {128, 11, 64}, UINT64_C(12960649082485441528)},
    {"interior-alternating-straight", {128, 12, 64}, UINT64_C(9670674781890933240)},
    {"interior-alternating-wrapped", {128, 13, 64}, UINT64_C(9670674781890933240)},
    {"whole-straight", {128, 14, 64}, UINT64_C(9017702099960045376)},
    {"whole-wrapped", {128, 15, 64}, UINT64_C(9017702099960045376)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
