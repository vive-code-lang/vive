#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<4> histories[] = {
    {"width-zero", {128, 0, 0, 0}, UINT64_C(231)},
    {"width-one", {128, 1, 0, 0}, UINT64_C(256876)},
    {"width-two", {128, 2, 0, 0}, UINT64_C(280891087)},
    {"width-65", {256, 65, 0, 0}, UINT64_C(11858680693303320684)},
    {"width-1025", {1280, 1025, 0, 0}, UINT64_C(6291863042515844204)},
    {"previously-wider", {128, 2, 16, 0}, UINT64_C(1128781179221218791)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
