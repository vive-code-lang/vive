#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"fill-drain", {256, 0}, UINT64_C(13171286029121933440)},
    {"batch-256", {512, 1}, UINT64_C(17188257893582020864)},
    {"window-1024", {1280, 2}, UINT64_C(8375346382746030720)},
    {"early-drop", {256, 3}, UINT64_C(6271911603881384992)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
