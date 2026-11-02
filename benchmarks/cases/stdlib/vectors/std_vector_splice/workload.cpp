#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word, Word, Word *);
    // Independent input and digest model: std_vector_common/oracles.py::splice.
    static constexpr vector_bench::Case<4> cases[] = {
        {"", {0, 0, 0, 0}, UINT64_C(7)},
        {"", {6, 1, 5, 2}, UINT64_C(9934134332365)},
        {"", {6, 5, 4, 2}, 0, false},
        {"", {6, 2, 7, 1}, 0, false},
        {"vector-splice-middle-one", {65536, 32768, 32769, 1}, UINT64_C(7424967483210367207)},
        {"vector-splice-grow", {65536, 32768, 32769, 16384}, UINT64_C(9222569426370191367)},
        {"vector-splice-remove", {65536, 16384, 32768, 1}, UINT64_C(17753447750252134631)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
