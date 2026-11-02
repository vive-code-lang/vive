#include "lifecycle.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(Word, Word, Word *);
    // The fixed client ignores its direction argument. Its independent oracle is the dynamic back case.
    static constexpr vector_bench::Case<2> cases[] = {
        {"", {0, 1}, UINT64_C(231)},
        {"", {16, 1}, UINT64_C(15175812164030225456)},
        {"vector-iter-fixed-back", {4096, 1}, UINT64_C(16249731747271126051)},
    };
    return vector_bench::exercise(reinterpret_cast<Kernel>(symbol), settings, cases);
}
