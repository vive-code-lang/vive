#include "frame_models.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(std::uint8_t *, std::size_t, Word, Word, Word, Word, Word, Word, Word *);
    static constexpr vector_bench::Input<6> cases[] = {
        {"", {0, 0, 0, 0, UINT64_MAX, 0}},
        {"", {8, 8, 2, 5, UINT64_MAX, 1}},
        {"", {4, UINT64_MAX, 0, 4, UINT64_MAX, 0}},
        {"sequence-deque-owner-seed-spare", {4096, 8192, 1024, 8192, UINT64_MAX, 0}},
        {"sequence-deque-owner-seed-grow", {4096, 4096, 1024, 8192, UINT64_MAX, 0}},
        {"sequence-deque-owner-generate", {4096, 8192, 1024, 8192, UINT64_MAX, 1}},
    };
    return vector_bench::exercise_frame(reinterpret_cast<Kernel>(symbol), settings, cases, vector_bench::resize);
}
