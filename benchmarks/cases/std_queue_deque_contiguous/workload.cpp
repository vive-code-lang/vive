#include "region.hpp"

namespace {
constexpr queue_bench::History<3> histories[] = {
    {"already-contiguous", {512, 512, 0}, UINT64_C(13264067117032431879)},
    {"shift-low", {512, 384, 64}, UINT64_C(5662910444680035527)},
    {"shift-high", {512, 384, 320}, UINT64_C(10793175358137699527)},
    {"rotate-free", {512, 448, 320}, UINT64_C(3516006020965548263)},
    {"rotate-zero", {512, 448, 192}, UINT64_C(2305186593719425255)},
    {"full-half", {512, 512, 256}, UINT64_C(16585607802038497543)},
    {"full-coprime", {512, 512, 255}, UINT64_C(12820144829071081735)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
