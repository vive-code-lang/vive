#include "frame_models.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(std::uint8_t *, std::size_t, Word, Word, Word, Word, Word, Word, Word *);
    static constexpr vector_bench::Input<6> cases[] = {
        {"", {0, 0, 0, 0, UINT64_MAX, 1}},
        {"", {6, 3, 1, 4, 1, 1}},
        {"", {6, 3, 2, 4, UINT64_MAX, 1}},
        {"", {6, 3, 6, 9, UINT64_MAX, 1}},
        {"vector-clone-borrowed-reuse", {4096, 2048, 1024, 3072, UINT64_MAX, 1}},
        {"vector-clone-borrowed-replace", {4096, 2048, 1024, 3072, UINT64_MAX, 2}},
    };
    return vector_bench::exercise_frame(reinterpret_cast<Kernel>(symbol), settings, cases, vector_bench::clone_range);
}
