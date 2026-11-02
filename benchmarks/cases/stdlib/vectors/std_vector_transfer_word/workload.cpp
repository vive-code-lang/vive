#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Expected digests come from core/bench/vector-transfer/measure.py.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 1}, UINT64_C(7623)},
        {"", {16, 8}, UINT64_C(6683121398998751)},
        {"vector-append-word-spare", {4096, 1}, UINT64_C(13616176091303556551)},
        {"vector-append-word-grow", {4096, 2}, UINT64_C(13616176091303556551)},
        {"vector-split-word", {4096, 3}, UINT64_C(8558304748124124615)},
        {"vector-reserve-word", {4096, 7}, UINT64_C(13616176091303556551)},
        {"vector-reserve-exact-word", {4096, 8}, UINT64_C(13616176091303556551)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
