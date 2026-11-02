// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
#include <array>
#include <fstream>
#include <vector>
namespace idct_bench {
using byte = std::uint8_t;
using Fn = bool (*)(byte *, std::size_t, byte *, std::size_t, std::uint64_t, std::uint64_t *);
constexpr int pitch = 320, extent = pitch*3 + 4, batch = 128;
struct Capture { std::array<byte, 48> before, after; };
struct alignas(32) Slot { std::array<byte, extent + 16> pixels; std::array<byte, 32> coeff; std::uint64_t written; };
inline void reset(Slot &s, const Capture &r, int lane) {
    for (int y = 0; y < 4; ++y)
        std::copy_n(r.before.begin() + 4*y, 4, s.pixels.begin() + lane + pitch*y);
    std::copy_n(r.before.begin()+16, 32, s.coeff.begin());
    s.written = 0xfee1dead;
}
inline bench::Sample exercise(void *symbol, const bench::Settings &settings, bool dc) {
    auto fn = reinterpret_cast<Fn>(symbol);
    std::ifstream stream("idct-capture.bin", std::ios::binary);
    bench::require(stream.good(), "missing retained H.264 records");
    std::array<byte,101> record;
    std::vector<Capture> rows;
    while (stream.read(reinterpret_cast<char *>(record.data()), record.size())) {
        if (record[0] != dc) continue;
        bench::require(record[1] == 64 && record[2] == 1 && record[3] == 0 && record[4] == 0, "unexpected stride");
        Capture r;
        std::copy_n(record.begin()+5, 48, r.before.begin());
        std::copy_n(record.begin()+53, 48, r.after.begin());
        rows.push_back(r);
    }
    bench::require(rows.size() == 128, "incomplete capture selection");
    std::array<Slot, batch> slots;
    for (std::size_t i = 0; i < rows.size(); ++i) {
        auto &s = slots[i];
        s.pixels.fill(0xa5);
        int lane = 4 * (i % 4);
        reset(s, rows[i], lane);
        auto expected = s.pixels;
        for (int y = 0; y < 4; ++y)
            std::copy_n(rows[i].after.begin()+4*y, 4, expected.begin()+lane+pitch*y);
        bench::require(fn(s.pixels.data()+lane, extent, s.coeff.data(), 32, pitch, &s.written) &&
                       s.written == 16 && s.pixels == expected &&
                       std::equal(s.coeff.begin(), s.coeff.end(), rows[i].after.begin()+16),
                       "H.264 transform differs from captured decoder output");
        reset(s, rows[i], lane);
        auto pixels = s.pixels;
        auto coeff = s.coeff;
        bench::require(!fn(s.pixels.data()+lane, extent-1, s.coeff.data(), 32, pitch, &s.written) &&
                       s.pixels == pixels && s.coeff == coeff && s.written == 0xfee1dead,
                       "short H.264 pixel window changed state");
    }
    std::uint64_t checksum = 0, elapsed = 0;
    auto run = [&](std::uint64_t calls, bool timed) {
        std::size_t index = settings.seed % rows.size();
        for (std::uint64_t done = 0; done < calls;) {
            auto n = std::min<std::uint64_t>(batch, calls - done);
            for (std::size_t j = 0; j < n; ++j) {
                reset(slots[j], rows[index], 4 * (j % 4));
                if (++index == rows.size()) index = 0;
            }
            auto start = std::chrono::steady_clock::now();
            for (std::size_t j = 0; j < n; ++j) {
                auto &s = slots[j];
                auto *p = s.pixels.data() + 4 * (j % 4);
                bench::require(fn(p, extent, s.coeff.data(), 32, pitch, &s.written), "H.264 transform refused");
                checksum += s.written + p[j % 4];
            }
            if (timed) elapsed += std::chrono::duration_cast<std::chrono::nanoseconds>(
                std::chrono::steady_clock::now() - start).count();
            done += n;
        }
    };
    run(std::min<std::uint64_t>(settings.calls, batch), false);
    run(settings.calls, true);
    return {elapsed, checksum};
}
}
