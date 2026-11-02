#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"back-forward", {256, 0}, UINT64_C(14547955465934079360)},
    {"mixed-reverse", {256, 1}, UINT64_C(4862001247386039680)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
