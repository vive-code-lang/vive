#include "region.hpp"

namespace {
constexpr queue_bench::Word quarter_digest = UINT64_C(12232687357762633856);
constexpr queue_bench::History<3> histories[] = {
    {"fill",   {256, 1, 0}, quarter_digest},
    {"rotate", {256, 1, 1}, quarter_digest},
    {"grow",   {256, 1, 2}, quarter_digest},
    {"drain",  {256, 1, 3}, quarter_digest},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
