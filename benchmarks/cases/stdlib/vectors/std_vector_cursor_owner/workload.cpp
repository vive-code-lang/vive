#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/vector-cursor-slice/measure.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 2}, UINT64_C(231)},
        {"", {16, 5}, UINT64_C(2120874762579856742)},
        {"vector-cursor-owner-into", {4096, 2}, UINT64_C(7148680305764346087)},
        {"vector-cursor-owner-drain", {4096, 4}, UINT64_C(2116634176774995399)},
        {"vector-cursor-owner-partial", {4096, 5}, UINT64_C(9252764110972066970)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
