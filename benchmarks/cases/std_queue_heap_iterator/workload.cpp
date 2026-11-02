#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<4> histories[] = {
    {"forward", {128, 0, 128, 127}, UINT64_C(9223372036856020992)},
    {"reverse", {128, UINT64_C(0x5555555555555555), 128, 127}, UINT64_C(9223372036871487488)},
    {"cloned-alternating", {128, UINT64_C(0xe4e4e4e4e4e4e4e4), 8, 127}, UINT64_C(9223372036863426620)},
    {"exhausted-clone", {128, UINT64_C(0xe4e4e4e4e4e4e4e4), 8, 263}, UINT64_C(0)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
