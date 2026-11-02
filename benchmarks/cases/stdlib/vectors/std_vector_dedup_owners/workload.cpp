#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/vector-dedup/measure.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 0}, UINT64_C(0)},
        {"", {16, 1}, UINT64_C(2506968)},
        {"vector-dedup-owners-distinct", {4096, 0}, UINT64_C(12005332775778582528)},
        {"vector-dedup-owners-runs", {4096, 1}, UINT64_C(18412135070152810496)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
