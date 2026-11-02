#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word, Word, Word *);
    // Independent input and digest model: std_vector_common/oracles.py::dedup.
    static constexpr vector_bench::Case<4> cases[] = {
        {"", {0, 0, 0, 0}, UINT64_C(231)},
        {"", {17, 3, 1, 4}, UINT64_C(9332829037938599919)},
        {"vector-dedup-by-projection", {65536, 4, 1, 0}, UINT64_C(4332933)},
        {"vector-dedup-by-equality", {65536, 2, 0, 0}, UINT64_C(10695048513321754854)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
