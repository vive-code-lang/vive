#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word, Word, Word *);
    // Independent input and digest model: std_vector_common/oracles.py::resize.
    static constexpr vector_bench::Case<4> cases[] = {
        {"", {0, 0, 0, 17}, UINT64_C(231)},
        {"", {5, 8, 7, 17}, UINT64_C(9960687599957)},
        {"", {2, 2, UINT64_MAX, 17}, 0, false},
        {"vector-resize-one", {4096, 4096, 4097, 17}, UINT64_C(1555442394017379833)},
        {"vector-resize-spare", {4096, 8192, 8192, 17}, UINT64_C(5435206414902632679)},
        {"vector-resize-shrink", {4096, 4096, 2048, 17}, UINT64_C(2613313851242611943)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
