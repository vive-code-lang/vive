#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"build-drop", {256, 0}, UINT64_C(10397195603514131591)},
    {"remove-ends", {256, 1}, UINT64_C(10397195603514131591)},
    {"remove-near-front", {256, 2}, UINT64_C(2654815470641121351)},
    {"remove-near-back", {256, 3}, UINT64_C(1015671926972211783)},
    {"remove-middle", {256, 4}, UINT64_C(9410686386483977351)},
    {"remove-scattered", {256, 5}, UINT64_C(12589524723976004551)},
    {"insert-ends", {256, 9}, UINT64_C(10397195603514131591)},
    {"insert-near-front", {256, 10}, UINT64_C(10397195603514131591)},
    {"insert-near-back", {256, 11}, UINT64_C(10397195603514131591)},
    {"insert-middle", {256, 12}, UINT64_C(873703644181383303)},
    {"insert-scattered", {256, 13}, UINT64_C(14217580711233569575)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
