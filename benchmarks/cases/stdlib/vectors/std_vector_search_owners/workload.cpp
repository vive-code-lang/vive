#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/vector-search/measure.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 1}, UINT64_C(0)},
        {"", {16, 3}, UINT64_C(12003497131989541450)},
        {"vector-search-owners-whole", {4096, 1}, UINT64_C(14659056135432369002)},
        {"vector-search-owners-window", {4096, 3}, UINT64_C(14659056135432369002)},
        {"vector-search-owners-whole-sequential", {4096, 0}, UINT64_C(12033596716639708680)},
        {"vector-search-owners-window-sequential", {4096, 2}, UINT64_C(12033596716639708680)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
