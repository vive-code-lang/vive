// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Compile beside the prepared Clang C++ meter to share its exact pixel arithmetic.
#include "baseline.cpp"

extern "C" bool guarded_stereo_peaks(const std::uint8_t* input, std::size_t input_size,
                                    std::uint8_t* output, std::size_t output_size,
                                    std::uint64_t left, std::uint64_t right,
                                    std::uint64_t width, std::uint64_t frames) {
    if (width != 2 && width != 4) return false;
    for (std::uint64_t frame = 0; frame < frames; ++frame) {
        const auto left_at = left + frame * width;
        const auto right_at = right + frame * width;
        if (input_size < width || left_at > input_size - width ||
            right_at > input_size - width || frame >= output_size) return false;
        auto peak = std::span(output + frame, 1);
        if (width == 2) fill<std::int16_t>(input + left_at, input + right_at, peak);
        else fill<std::int32_t>(input + left_at, input + right_at, peak);
    }
    return true;
}
