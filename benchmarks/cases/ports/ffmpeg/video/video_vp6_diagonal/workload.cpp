// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include "ranges.hpp"
#include <algorithm>
#include <array>
#include <cstring>
#include <fstream>
#include <limits>
#include <vector>

namespace {
using video::byte;
using video::word;
using Fn = bool (*)(const byte *, std::size_t, byte *, std::size_t, byte *, std::size_t,
                    word, word, word, word, word, word, word, word, word, word, word);
constexpr std::size_t guard = 16;

unsigned le16(const byte *p) { return unsigned(p[0]) | unsigned(p[1]) << 8; }
unsigned le32(const byte *p) { return le16(p) | le16(p+2) << 16; }

struct Block {
    std::int32_t stride;
    std::size_t source_size, dest_size;
    word first, output;
    std::array<int, 4> h, v;
    std::array<byte, 64> golden;
    std::vector<byte> source, dest;
    std::array<byte, 88+2*guard> scratch;

    explicit Block(const std::array<byte, 205> &record) {
        stride = std::int32_t(le32(record.data()));
        auto pitch = std::size_t(stride < 0 ? -stride : stride);
        bench::require(pitch >= 11, "invalid captured VP6 stride");
        source_size = 10*pitch + 11;
        dest_size = 7*pitch + 8;
        first = stride < 0 ? 10*pitch : 0;
        output = stride < 0 ? 7*pitch : 0;
        source.assign(source_size + 2*guard, 0xb5);
        dest.resize(dest_size + 2*guard);
        for (unsigned k = 0; k < 4; ++k) {
            h[k] = std::int16_t(le16(record.data()+4+2*k));
            v[k] = std::int16_t(le16(record.data()+12+2*k));
        }
        for (int y = 0; y < 11; ++y)
            std::copy_n(record.data()+20+11*y, 11,
                        source.data()+guard+std::ptrdiff_t(first)+std::ptrdiff_t(y)*stride);
        std::copy_n(record.data()+141, 64, golden.begin());
    }

    bool invoke(Fn fn, const byte *src, std::size_t sl, byte *dst, std::size_t dl,
                byte *tmp, std::size_t tl, word start, word result) const {
        return fn(src, sl, dst, dl, tmp, tl, start, result, word(stride),
                  word(h[0]), word(h[1]), word(h[2]), word(h[3]),
                  word(v[0]), word(v[1]), word(v[2]), word(v[3]));
    }

    bool run(Fn fn) {
        return invoke(fn, source.data()+guard, source_size, dest.data()+guard, dest_size,
                      scratch.data()+guard, 88, first, output);
    }
};

bool fits(word position, unsigned width, std::size_t size) {
    return position <= size && width <= size - std::size_t(position);
}

byte reference_pixel(const byte *pixels, unsigned distance, const std::array<int, 4> &weights) {
    int sum = 64;
    for (unsigned i = 0; i < 4; ++i) sum += int(pixels[i*distance])*weights[i];
    return byte(std::clamp(sum >> 7, 0, 255));
}

void check(Fn fn, Block &b, std::size_t sl, std::size_t dl, std::size_t tl, word first, word output) {
    std::fill(b.dest.begin(), b.dest.end(), 0xcd);
    b.scratch.fill(0xd6);
    auto expected_dest = b.dest;
    auto expected_scratch = b.scratch;
    bool ok = true;
    word read = first;
    for (unsigned y = 0; y < 11 && ok; ++y, read += word(b.stride)) {
        ok = fits(read, 11, sl) && fits(8*y, 8, tl);
        if (ok)
            for (unsigned x = 0; x < 8; ++x)
                expected_scratch[guard+8*y+x] = reference_pixel(b.source.data()+guard+read+x, 1, b.h);
    }
    word write = output;
    for (unsigned y = 0; y < 8 && ok; ++y, write += word(b.stride)) {
        ok = fits(write, 8, dl);
        if (ok)
            for (unsigned x = 0; x < 8; ++x)
                expected_dest[guard+write+x] = reference_pixel(expected_scratch.data()+guard+8*y+x, 8, b.v);
    }
    bool result = b.invoke(fn, b.source.data()+guard, sl, b.dest.data()+guard, dl,
                           b.scratch.data()+guard, tl, first, output);
    bench::require(result == ok && b.dest == expected_dest && b.scratch == expected_scratch,
                   "VP6 diagonal status, complete views or guard bytes differ");
    if (ok && first == b.first && output == b.output)
        for (int y = 0; y < 8; ++y)
            bench::require(std::equal(b.golden.begin()+8*y, b.golden.begin()+8*y+8,
                           b.dest.data()+guard+std::ptrdiff_t(output)+std::ptrdiff_t(y)*b.stride),
                           "VP6 diagonal differs from the registered FFmpeg output");
}

void check_refusals(Fn fn, Block &b) {
    check(fn, b, b.source_size-1, b.dest_size, 88, b.first, b.output);
    check(fn, b, b.source_size, b.dest_size-1, 88, b.first, b.output);
    check(fn, b, b.source_size, b.dest_size, 87, b.first, b.output);
    check(fn, b, b.source_size, 0, 88, b.first, b.output);
    check(fn, b, b.source_size, b.dest_size, 88, std::numeric_limits<word>::max(), b.output);
    auto source = b.source;
    auto dest = b.dest;
    auto scratch = b.scratch;
    bench::require(!b.invoke(fn, b.source.data()+guard, b.source_size, b.source.data()+guard+1, b.dest_size,
                             b.scratch.data()+guard, 88, b.first, b.output), "VP6 read/write overlap accepted");
    bench::require(!b.invoke(fn, b.source.data()+guard, b.source_size, b.dest.data()+guard, b.dest_size,
                             b.dest.data()+guard+2, 88, b.first, b.output), "VP6 writable overlap accepted");
    bench::require(b.source == source && b.dest == dest && b.scratch == scratch, "VP6 overlap changed an output");
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    auto fn = reinterpret_cast<Fn>(symbol);
    std::ifstream input("blocks.bin", std::ios::binary);
    std::array<byte, 8> header{};
    require(bool(input.read(reinterpret_cast<char *>(header.data()), 8)) &&
            std::memcmp(header.data(), "V6D1", 4) == 0, "missing VP6 callback records");
    std::vector<Block> blocks;
    unsigned count = le32(header.data()+4);
    for (unsigned i = 0; i < count; ++i) {
        std::array<byte, 205> record{};
        require(bool(input.read(reinterpret_cast<char *>(record.data()), record.size())), "short VP6 callback record");
        Block b(record);
        check(fn, b, b.source_size, b.dest_size, 88, b.first, b.output);
        if ((b.stride < 0) == (settings.shape == "negative")) blocks.push_back(std::move(b));
    }
    require(input.peek() == std::char_traits<char>::eof() && !blocks.empty(), "wrong VP6 callback corpus or pitch");
    check_refusals(fn, blocks.front());
    return measure(settings, [&](std::uint64_t i) {
        auto &b = blocks[i % blocks.size()];
        bool ok = b.run(fn);
        return word(ok) + b.dest[guard+b.output+(i&7)] + b.scratch[guard+(i%88)];
    });
}
