#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<4> histories[] = {
    {"dense-middle", {64, 96, 32, UINT64_MAX}, UINT64_C(11616188731090847345)},
    {"striped-middle", {64, 96, 32, UINT64_C(0xaaaaaaaaaaaaaaaa)}, UINT64_C(5684086598632920401)},
    {"sparse-front", {64, 96, 0, UINT64_C(0x8000000000000101)}, UINT64_C(1412096765658506998)},
    {"sparse-end", {64, 96, 64, UINT64_C(0x8000000000000101)}, UINT64_C(15436700685786675958)},
    {"already-fit", {64, 64, 32, UINT64_MAX}, UINT64_C(13906550022261703281)},
    {"invalid-cut", {64, 96, 65, UINT64_C(0xaaaaaaaaaaaaaaaa)}, UINT64_C(2890033645619364191)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
