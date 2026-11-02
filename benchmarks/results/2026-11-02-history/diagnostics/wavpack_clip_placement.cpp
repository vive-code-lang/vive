// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Run every WavPack clipping implementation on the same two resident addresses.
#include "bench.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <dlfcn.h>
#include <fstream>
#include <iostream>
#include <iterator>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {
using Byte = std::uint8_t;
using Word = std::uint64_t;
using Kernel = bool (*)(const Byte *, std::size_t, Byte *, std::size_t,
                        Word, Word, Word, Word, Word);
using Library = std::unique_ptr<void, decltype(&dlclose)>;

constexpr std::size_t plane_bytes = 256 * sizeof(std::int32_t);
constexpr std::size_t field_bytes = 5 * 80;
constexpr std::size_t capture_plane_offset = 24 + field_bytes + plane_bytes;
constexpr std::size_t guard_bytes = 8;
constexpr Byte sentinel = 0xbd;

struct Arm {
    std::string_view label;
    Library library;
    Kernel kernel;
};

Arm load_arm(const char *label, const char *path, const char *symbol) {
    Library library(dlopen(path, RTLD_NOW | RTLD_LOCAL), dlclose);
    if (!library) throw std::runtime_error(dlerror());
    auto kernel = reinterpret_cast<Kernel>(dlsym(library.get(), symbol));
    if (!kernel) throw std::runtime_error(dlerror());
    return {label, std::move(library), kernel};
}

std::vector<Byte> read_bytes(const char *path) {
    std::ifstream input(path, std::ios::binary);
    if (!input) throw std::runtime_error(std::string("cannot open ") + path);
    return {std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
}

bool clip(Kernel kernel, const Byte *src, std::size_t length, Byte *dst,
          std::size_t capacity, Word declared, Word post) {
    return kernel(src, length, dst, capacity, 8, 0xff800000, 0x7fffff, declared, post);
}

void check_output(const Byte *dst, const std::vector<Byte> &golden) {
    bench::require(std::equal(golden.begin(), golden.end(), dst), "stock hybrid PCM mismatch");
    bench::require(std::all_of(dst + plane_bytes, dst + plane_bytes + guard_bytes,
                               [](Byte byte) { return byte == sentinel; }), "clip output overrun");
}

void qualify(Kernel kernel, const Byte *src, Byte *dst, const std::vector<Byte> &golden) {
    std::fill_n(dst, plane_bytes + guard_bytes, sentinel);
    bench::require(!clip(kernel, src, plane_bytes - 1, dst, plane_bytes, 0, 8) &&
                   !clip(kernel, src, plane_bytes, dst, plane_bytes - 1, 0, 8),
                   "invalid geometry was accepted");
    bench::require(std::all_of(dst, dst + plane_bytes + guard_bytes,
                               [](Byte byte) { return byte == sentinel; }), "refusal modified output");

    // The captured block stays within the limits. These four samples also
    // exercise saturation, signed shifts and in-range values at the boundary.
    constexpr std::array<Byte, 16> edges = {0,0,0,128, 255,255,255,127, 255,255,255,255, 1,0,0,0};
    constexpr std::array<Byte, 16> clamped = {0,0,0,128, 0,240,255,127, 0,240,255,255, 0,16,0,0};
    bench::require(clip(kernel, edges.data(), edges.size(), dst, edges.size(), 4, 12) &&
                   std::equal(clamped.begin(), clamped.end(), dst), "signed clipping mismatch");
    bench::require(clip(kernel, src, plane_bytes, dst, plane_bytes, 0, 8), "valid clip refused");
    check_output(dst, golden);
}

Word expected_checksum(const std::vector<Byte> &golden, Word calls, Word seed) {
    const Word cycle = std::accumulate(golden.begin(), golden.end(), Word{0});
    const auto sum = [&](Word count) {
        Word value = (count / plane_bytes) * cycle;
        for (Word i = 0; i < count % plane_bytes; ++i) value += golden[(seed + i) % plane_bytes];
        return value;
    };
    return sum(std::min<Word>(calls, 64)) + sum(calls);
}

void replay(const std::vector<Arm> &arms, Word calls, Word blocks) {
    const auto capture = read_bytes("hybrid.bin");
    const auto golden = read_bytes("s32le.bin");
    bench::require(capture.size() == 24 + 2 * field_bytes + 2 * plane_bytes &&
                   golden.size() == plane_bytes, "missing 24-bit hybrid WavPack block");

    alignas(64) std::array<Byte, plane_bytes + 128> input{}, output{};
    for (unsigned src_offset : {0u, 8u, 24u, 40u, 56u}) {
        Byte *src = input.data() + src_offset;
        std::copy_n(capture.data() + capture_plane_offset, plane_bytes, src);
        for (unsigned dst_offset : {0u, 16u, 32u, 48u}) {
            Byte *dst = output.data() + dst_offset;
            for (const auto &arm : arms) qualify(arm.kernel, src, dst, golden);
            for (Word block = 0; block < blocks; ++block) {
                const Word seed = 893 + 137 * block;
                const Word expected = expected_checksum(golden, calls, seed);
                for (std::size_t step = 0; step < arms.size(); ++step) {
                    const auto &arm = arms[(block + step) % arms.size()];
                    if (calls) std::fill_n(dst, plane_bytes + guard_bytes, sentinel);
                    const auto sample = bench::measure({"24-bit", calls, seed}, [&](Word i) {
                        clip(arm.kernel, src, plane_bytes, dst, plane_bytes, 0, 8);
                        return dst[(i + seed) % plane_bytes];
                    });
                    check_output(dst, golden);
                    bench::require(sample.checksum == expected, "sample checksum differs from stock PCM");
                    std::cout << src_offset << '\t' << dst_offset << '\t' << block << '\t' << arm.label
                              << '\t' << sample.nanoseconds << '\t' << calls << '\t' << sample.checksum << '\n';
                }
            }
        }
    }
}
} // namespace

int main(int argc, char **argv) {
    if (argc < 6 || (argc - 3) % 3 != 0) {
        std::cerr << "usage: wavpack_clip_placement CALLS BLOCKS LABEL LIBRARY SYMBOL [...]\n";
        return 2;
    }
    try {
        const Word calls = std::stoull(argv[1]);
        const Word blocks = std::stoull(argv[2]);
        std::vector<Arm> arms;
        for (int i = 3; i < argc; i += 3) arms.push_back(load_arm(argv[i], argv[i + 1], argv[i + 2]));
        replay(arms, calls, blocks);
    } catch (const std::exception &e) {
        std::cerr << "WavPack placement: " << e.what() << '\n';
        return 1;
    }
}
