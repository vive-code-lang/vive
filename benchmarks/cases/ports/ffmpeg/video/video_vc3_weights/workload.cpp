// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include "tables.hpp"
#include <array>
#include <cstring>

using Byte = std::uint8_t;
using Kernel = bool (*)(const Byte*, std::size_t, Byte*, std::size_t, std::uint64_t, std::uint64_t);
using Plane = std::array<Byte, 256>;

static void check(Kernel scale) {
    for (const auto &cid : weights) for (const auto &plane : cid) {
        for (unsigned q : {0u, 1u, 41u, 1023u, 2047u}) for (unsigned big : {0u, 1u, 3u}) {
            std::array<Byte, 288> actual, expected;
            actual.fill(0xa5);
            expected = actual;
            for (unsigned i = 0; i < 64; ++i) for (unsigned b = 0; b < 4; ++b)
                expected[16+4*i+b] = Byte((q*plane[i]) >> (8*(big ? 3-b : b)));
            bench::require(scale(plane, 64, actual.data()+16, 256, q, big) && actual==expected,
                           "VC-3 quantization table or guard differs");
        }
    }
    std::array<Byte, 600> storage;
    storage.fill(0x7e);
    const auto original = storage;
    for (auto layout : {std::array<unsigned,4>{3,63,124,256}, {3,64,124,255},
                        {3,64,65,256}, {65,64,23,256}, {1,64,1,256}, {3,120,80,256}}) {
        bench::require(!scale(storage.data()+layout[0], layout[1], storage.data()+layout[2], layout[3], 7, 0)
                       && storage == original, "VC-3 short or overlapping physical views changed output");
    }
    bench::require(!scale(storage.data(),64,storage.data()+64,256,2048,0) && storage == original,
                   "VC-3 accepted an oversized qscale");
    bench::require(scale(storage.data(),64,storage.data()+64,256,7,0),
                   "VC-3 refused adjacent complete views");
}

struct Macroblock { std::uint16_t q; Byte luma, chroma; };

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    auto scale = reinterpret_cast<Kernel>(symbol);
    check(scale);
    std::array<std::array<Macroblock,8>,256> histories{};
    std::uint32_t state = 129137;
    unsigned q = 0;
    for (auto &history : histories) for (unsigned i=0; i<history.size(); ++i) {
        state = state * 1664525u + 1013904223u;
        if (settings.shape == "changing" || i == 0) q = state >> 21;
        history[i] = {std::uint16_t(q), Byte((state>>12)&63), Byte((state>>6)&63)};
    }
    Plane luma, chroma;
    constexpr unsigned big = __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__;
    return bench::measure(settings, [&](std::uint64_t iteration) {
        auto index = (iteration+settings.seed) & 255;
        const auto &cid = weights[index&1];
        unsigned previous = 2048;
        std::uint64_t receipt = 0;
        for (auto block : histories[index]) {
            if (block.q != previous) {
                scale(cid[0],64,luma.data(),luma.size(),block.q,big);
                scale(cid[1],64,chroma.data(),chroma.size(),block.q,big);
                previous = block.q;
            }
            std::uint32_t y, c;
            std::memcpy(&y, luma.data()+4*block.luma, sizeof(y));
            std::memcpy(&c, chroma.data()+4*block.chroma, sizeof(c));
            receipt += y+c;
        }
        return receipt;
    });
}
