#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"full-left", {256, 0}, UINT64_C(11040724685083184896)},
    {"full-right", {256, 1}, UINT64_C(3103451710623125248)},
    {"spare-left", {256, 2}, UINT64_C(11040724685083184896)},
    {"spare-right", {256, 3}, UINT64_C(3103451710623125248)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
