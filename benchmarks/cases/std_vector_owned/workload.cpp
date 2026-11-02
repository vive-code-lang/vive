#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/owned-vector/run.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 0}, UINT64_C(0)},
        {"", {16, 1}, UINT64_C(11539329814709092444)},
        {"vector-owned-grow", {4096, 0}, UINT64_C(17957771089578359808)},
        {"vector-owned-reserved", {4096, 1}, UINT64_C(17957771089578359808)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
