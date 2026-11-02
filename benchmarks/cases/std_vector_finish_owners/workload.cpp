#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/compact-finish/measure.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 1}, UINT64_C(0)},
        {"", {16, 3}, UINT64_C(0)},
        {"vector-finish-owners-quarter", {4096, 1}, UINT64_C(7751052856453120000)},
        {"vector-finish-owners-all", {4096, 3}, UINT64_C(0)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
