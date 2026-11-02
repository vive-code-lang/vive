#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word, Word, Word *);
    // Independent input and digest model: std_vector_common/oracles.py::extract.
    static constexpr vector_bench::Case<4> cases[] = {
        {"", {0, 0, 0, 2}, UINT64_C(231)},
        {"", {9, 2, 7, 3}, UINT64_C(22696972509881868)},
        {"", {9, 8, 7, 2}, 0, false},
        {"", {9, 0, 10, 1}, 0, false},
        {"vector-extract-middle", {4096, 1024, 3072, 2}, UINT64_C(4479622390784671975)},
        {"vector-extract-stop-one", {4096, 1024, 3072, 3}, UINT64_C(1989133753840811464)},
        {"vector-retain-mut", {4096, 0, 4096, 6}, UINT64_C(15486265999238203623)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
