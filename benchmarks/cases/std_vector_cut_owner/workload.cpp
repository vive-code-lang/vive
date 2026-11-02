#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/vector-truncate/measure.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 2}, UINT64_C(251559)},
        {"", {16, 3}, UINT64_C(8479437167823505737)},
        {"vector-truncate-owner", {4096, 2}, UINT64_C(5044536327552908664)},
        {"vector-clear-refill-owner", {4096, 3}, UINT64_C(10542286777663627873)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
