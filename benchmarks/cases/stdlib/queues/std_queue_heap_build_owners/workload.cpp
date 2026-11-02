#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"permuted", {256, 0}, UINT64_C(8722403311481146608)},
    {"ascending", {256, 1}, UINT64_C(8722403311481146608)},
    {"descending", {256, 2}, UINT64_C(8722403311481146608)},
    {"duplicate-ranks", {256, 3}, UINT64_C(13251830660572698356)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
