#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"full-left", {256, 0}, UINT64_C(16356277707457857408)},
    {"full-right", {256, 1}, UINT64_C(2301467099679852416)},
    {"spare-left", {256, 2}, UINT64_C(16356277707457857408)},
    {"spare-right", {256, 3}, UINT64_C(2301467099679852416)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
