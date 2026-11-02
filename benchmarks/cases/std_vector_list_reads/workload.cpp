#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/sequence-reads/measure.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 0}, UINT64_C(0)},
        {"", {16, 1}, UINT64_C(6399626324567464734)},
        {"sequence-list-forward", {4096, 0}, UINT64_C(5717998231915564638)},
        {"sequence-list-reverse", {4096, 1}, UINT64_C(9718897097690287710)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
