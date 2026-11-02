#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/vector-iteration/measure.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 1}, UINT64_C(231)},
        {"", {16, 4}, UINT64_C(12063853390970736668)},
        {"vector-iter-words-back", {4096, 1}, UINT64_C(16249731747271126051)},
        {"vector-iter-words-both", {4096, 2}, UINT64_C(5901558361332743491)},
        {"vector-iter-words-collect", {4096, 4}, UINT64_C(7269948953395485539)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
