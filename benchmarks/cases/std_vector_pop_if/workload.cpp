#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word, Word, Word *);
    // Independent input and digest model: std_vector_common/oracles.py::pop.
    static constexpr vector_bench::Case<4> cases[] = {
        {"", {0, 1, 5, 0}, UINT64_C(7)},
        {"", {5, 2, 17, 3}, UINT64_C(603187910)},
        {"vector-pop-if-keep", {4096, 0, 5, 0}, UINT64_C(11197700416838576391)},
        {"vector-pop-if-remove", {4096, 1, 5, 0}, UINT64_C(7542548519514155272)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
