// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <vector>

namespace {
using Byte = std::uint8_t;
using Word = std::uint64_t;
constexpr Word plane_frames = 44100;

std::int64_t signed_pcm(const Byte* bytes, Word width) {
    std::int64_t value = 0;
    for (Word i = 0; i < width; ++i)
        value |= std::int64_t(bytes[i]) << (i * 8);
    const auto modulus = std::int64_t{1} << (width * 8);
    return value >= modulus / 2 ? value - modulus : value;
}

struct Frame {
    std::vector<Byte> samples;
    Word left, right, width, frames, capacity;
};

Frame make_frame(std::string_view shape) {
    const Word width = shape.substr(0, 3) == "s16" ? 2 : 4;
    const Word plane_bytes = width * plane_frames;
    std::ifstream file(width == 2 ? "pcm16.bin" : "pcm32.bin", std::ios::binary);
    std::vector<Byte> samples{std::istreambuf_iterator<char>(file), {}};
    bench::require(samples.size() == 2 * plane_bytes, "missing original stereo PCM");
    Frame frame{std::move(samples), 0, plane_bytes, width, plane_frames, plane_frames};
    const auto mode = shape.substr(4);
    if (mode == "offset") {
        std::vector<Byte> swapped{0x89, 0x11, 0xf3};
        const auto middle = frame.samples.begin() + plane_bytes;
        swapped.insert(swapped.end(), middle, frame.samples.end());
        swapped.insert(swapped.end(), {0xb0, 0xb1, 0xb2, 0xb3, 0xb4});
        swapped.insert(swapped.end(), frame.samples.begin(), middle);
        frame.samples = std::move(swapped);
        frame.left = plane_bytes + 8;
        frame.right = 3;
    } else if (mode == "fragment") {
        frame.left += 9 * width;
        frame.right += 9 * width;
        frame.capacity = frame.frames = 127;
    } else if (mode == "short") {
        frame.frames = 4096;
        frame.capacity = 4087;
    } else if (mode == "prefix") {
        frame.capacity = frame.frames = 1024;
    }
    return frame;
}
}

bench::Sample bench::exercise(void* symbol, const Settings& settings) {
    using Meter = bool (*)(const Byte*, std::size_t, Byte*, std::size_t,
                           Word, Word, Word, Word);
    const auto meter = reinterpret_cast<Meter>(symbol);
    const auto frame = make_frame(settings.shape);
    std::vector<Byte> expected(frame.capacity + 16, 0xaf);
    for (Word i = 0; i < frame.capacity; ++i) {
        const auto left = signed_pcm(&frame.samples[frame.left + i * frame.width], frame.width);
        const auto right = signed_pcm(&frame.samples[frame.right + i * frame.width], frame.width);
        const auto peak = std::max(std::abs(left), std::abs(right)) >> (frame.width * 8 - 9);
        expected[8 + i] = static_cast<Byte>(std::min<std::int64_t>(255, peak));
    }
    std::vector<Byte> output(expected.size(), 0xaf);
    const auto call = [&](Word width) {
        return meter(frame.samples.data(), frame.samples.size(), output.data() + 8,
                     frame.capacity, frame.left, frame.right, width, frame.frames);
    };
    require(!call(3) && output == std::vector<Byte>(expected.size(), 0xaf),
            "invalid sample width changed the output");
    require(call(frame.width) == (frame.capacity == frame.frames) && output == expected,
            "stereo peak bytes, guards or partial refusal differ");
    return measure(settings, [&](Word i) {
        const bool complete = call(frame.width);
        return Word(output[8 + (i + settings.seed) % frame.capacity]) + complete;
    });
}
