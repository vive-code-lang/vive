#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/sequence-shrink/measure.py::expected.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 1}, UINT64_C(7657)},
        {"", {16, 2}, UINT64_C(252681)},
        {"sequence-shrink-vector-owner", {4096, 1}, UINT64_C(884739681801378281)},
        {"sequence-shrink-vector-owner-sparse", {4096, 2}, UINT64_C(12914873323971374441)},
        {"sequence-shrink-vector-owner-floor", {4096, 3}, UINT64_C(884739681801378281)},
        {"sequence-shrink-vector-owner-full-floor", {4096, 0}, UINT64_C(884739681801378281)},
        {"sequence-shrink-vector-owner-empty", {4096, 4}, UINT64_C(7657)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
