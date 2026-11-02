// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
#include <array>
#include <vector>

namespace rows {
using Byte = std::uint8_t;
using Word = std::uint64_t;
struct Shape {
    std::string_view name;
    unsigned samples, width;
    bool big = false, difference = false, short_reference = false, odd_output = false;
    Word cutoff = 17, limits = (Word(14) << 16) + 11;
};

constexpr Shape shapes[] = {
    {"u8-31",31,1}, {"u8-320",320,1}, {"u16le-320",320,2}, {"u16be-31",31,2,true},
    {"u8-wide-capture",31,1,false,false,false,false,65536,(Word(65536) << 16)+259},
    {"u8-difference-320",320,1,false,true}, {"u16le-difference-320",320,2,false,true},
    {"u16be-difference-31",31,2,true,true}, {"short-reference",31,2,false,false,true},
    {"odd-output",31,2,true,false,false,true},
};
constexpr unsigned guard = 17;

struct Row {
    const Shape &shape;
    std::array<std::vector<Byte>,3> planes;
    std::array<unsigned,3> lengths;
    std::vector<Byte> expected;
    unsigned bytes, written;
    const Byte *plane(unsigned i) const { return planes[i].data() + guard; }
};

inline void encode(Byte *out, Word value, const Shape &s) {
    for (unsigned i=0; i<s.width; ++i)
        out[i] = Byte(value >> (8 * (s.big ? s.width-1-i : i)));
}

template<class Oracle>
Row make_row(const Shape &s, std::uint32_t seed, Oracle oracle) {
    const unsigned n = s.samples * s.width;
    Row row{s, {}, {n, n-unsigned(s.short_reference), n}, {}, n-unsigned(s.odd_output), 0};
    for (auto &p : row.planes) p.assign(n+2*guard, 0x7e);
    row.expected.assign(n+2*guard, 0xa5);
    row.written = std::min(row.lengths[1], row.bytes) / s.width * s.width;
    const Word mask = s.width == 1 ? 255 : 65535;
    for (unsigned i=0; i<s.samples; ++i) {
        std::array<Word,3> pixel;
        for (unsigned p=0; p<3; ++p) {
            seed = seed*1664525u+1013904223u;
            pixel[p] = (seed >> 8) & mask;
            if ((i+p)%13 == 0) pixel[p] = mask;
            if ((i+2*p)%17 == 0) pixel[p] = 0;
            encode(row.planes[p].data()+guard+i*s.width, pixel[p], s);
        }
        if (i*s.width < row.written)
            encode(row.expected.data()+guard+i*s.width, oracle(s,pixel), s);
    }
    return row;
}

template<class Call, class Oracle>
bench::Sample exercise(const bench::Settings &settings, Call call, Oracle oracle) {
    const auto *selected = std::find_if(std::begin(shapes), std::end(shapes),
        [&](const Shape &s){return s.name == settings.shape;});
    bench::require(selected != std::end(shapes), "unknown masked row");
    std::vector<Row> corpus;
    for (unsigned i=0; i<8; ++i) corpus.push_back(make_row(*selected, settings.seed+i, oracle));
    std::vector<Byte> output(corpus.front().expected.size(), 0xa5);
    for (auto &row : corpus) {
        std::fill(output.begin(), output.end(), 0xa5);
        bool ok = call(row, output.data()+guard);
        bench::require(ok == (row.written == row.bytes) && output == row.expected,
                       "masked row differs in output, accepted prefix, or guard");
    }
    auto &overlap = corpus.front();
    auto original = overlap.planes[0];
    bench::require(!call(overlap, overlap.planes[0].data()+guard) && overlap.planes[0]==original,
                   "masked row accepted overlapping input and output");
    return bench::measure(settings, [&](std::uint64_t iteration) {
        const auto &row=corpus[iteration%corpus.size()];
        bool ok=call(row,output.data()+guard);
        return Word(output[guard+iteration%row.written])+ok;
    });
}
}
