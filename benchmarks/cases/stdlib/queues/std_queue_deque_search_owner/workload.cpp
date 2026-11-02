#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"straight-build", {256, 0}, UINT64_C(9638645015700172551)},
    {"wrapped-build", {256, 1}, UINT64_C(9638645015700172551)},
    {"ordered-straight", {256, 2}, UINT64_C(11824322808026140058)},
    {"ordered-wrapped", {256, 3}, UINT64_C(11824322808026140058)},
    {"shuffled-straight", {256, 4}, UINT64_C(13810583986923139677)},
    {"shuffled-wrapped", {256, 5}, UINT64_C(13810583986923139677)},
    {"resident-straight", {256, 6}, UINT64_C(9429455184828944368)},
    {"resident-wrapped", {256, 7}, UINT64_C(9429455184828944368)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
