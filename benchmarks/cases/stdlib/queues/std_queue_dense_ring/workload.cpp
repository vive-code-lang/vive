#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"cap5", {5, 512}, UINT64_C(15650288371714564589)},
    {"cap257", {257, 512}, UINT64_C(7307575277274963001)},
    {"cap1025", {1025, 512}, UINT64_C(1831766686561708202)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
