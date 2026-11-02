#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // Independent input and digest model: std_vector_common/oracles.py::flatten.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 0}, UINT64_C(0)},
        {"", {1, 7}, UINT64_C(651054983876)},
        {"", {3, 0}, UINT64_C(0)},
        {"vector-flatten-width-three", {3, 4096}, UINT64_C(12066507807555713024)},
        {"vector-flatten-width-eight", {8, 4096}, UINT64_C(2614385757554819072)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
