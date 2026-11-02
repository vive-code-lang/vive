#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/vector-shifts/measure.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 1}, UINT64_C(0)},
        {"", {16, 1}, UINT64_C(1545988346302068312)},
        {"vector-index-ordered", {4096, 1}, UINT64_C(10351685948537158336)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
