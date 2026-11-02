#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word, Word *);
    // Independent input and digest model: std_vector_common/oracles.py::linked.
    static constexpr vector_bench::Case<3> cases[] = {
        {"", {0, 85, UINT64_MAX}, UINT64_C(0)},
        {"", {16, 85, UINT64_MAX}, UINT64_C(10786830685139981824)},
        {"sequence-linked-extract-half", {65536, 85, UINT64_MAX}, UINT64_C(8127017864698527744)},
        {"sequence-linked-extract-stop", {65536, 85, 8}, UINT64_C(7708757942754139664)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
