#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/vector-drain/measure.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 3}, UINT64_C(251559)},
        {"", {16, 11}, UINT64_C(8036309121670778603)},
        {"vector-drain-owner-both", {4096, 3}, UINT64_C(17222113297171960375)},
        {"vector-drain-owner-first", {4096, 10}, UINT64_C(7902053695502083191)},
        {"vector-drain-owner-drop", {4096, 11}, UINT64_C(3255382845903999543)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
