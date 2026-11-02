#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/vector-iteration/measure.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 1}, UINT64_C(231)},
        {"", {16, 4}, UINT64_C(3964827544472272123)},
        {"vector-iter-owners-back", {4096, 1}, UINT64_C(14132084768205130356)},
        {"vector-iter-owners-both", {4096, 2}, UINT64_C(10095769278427902932)},
        {"vector-iter-owners-collect", {4096, 4}, UINT64_C(5520772335716328052)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
