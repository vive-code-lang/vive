#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"fill-drain", {256, 0}, UINT64_C(2002504840453607424)},
    {"batch-256", {512, 1}, UINT64_C(10594734955975909376)},
    {"window-1024", {1280, 2}, UINT64_C(16723926281657520128)},
    {"early-drop", {256, 3}, UINT64_C(1991003527607096320)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
