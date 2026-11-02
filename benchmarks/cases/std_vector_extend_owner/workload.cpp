#include "frame_models.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using vector_bench::Word;
    using Kernel = bool (*)(std::uint8_t *, std::size_t, Word, Word, Word, Word, Word *);
    static constexpr vector_bench::Input<4> cases[] = {
        {"", {0, 0, 0, 0}},
        {"", {8, 16, 1, 6}},
        {"", {8, 8, 7, 6}},
        {"", {8, 8, 2, 9}},
        {"vector-extend-owner-spare", {65536, 98304, 16384, 49152}},
        {"vector-extend-owner-relocate", {65536, 65536, 16384, 49152}},
    };
    return vector_bench::exercise_frame(reinterpret_cast<Kernel>(symbol), settings, cases, vector_bench::extend);
}
