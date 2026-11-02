#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/vector-dedup/measure.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 0}, UINT64_C(0)},
        {"", {16, 1}, UINT64_C(2211)},
        {"vector-dedup-words-distinct", {4096, 0}, UINT64_C(17920747751180273664)},
        {"vector-dedup-words-runs", {4096, 1}, UINT64_C(5680785377942659328)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
