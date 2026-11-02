// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "batches.hpp"
#include <array>

using Byte = std::uint8_t;
using Word = std::uint64_t;
using Palette = bool (*)(const Byte *, size_t, Byte *, size_t, Word, Word);
struct Table {
    std::array<Byte, 1024> native{};
    std::array<Byte, 1085> packet{}, expected{};
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto encode = reinterpret_cast<Palette>(symbol);
    constexpr size_t count = 8;
    std::array<Table, count> tables;
    for (size_t slot = 0; slot < count; ++slot) {
        auto &table = tables[slot];
        table.packet.fill(0xc7);
        table.expected = table.packet;
        for (size_t i = 0; i < 256; ++i) {
            const bool used = slot % 2 || i < 16;
            for (size_t channel = 0; channel < 4; ++channel) {
                Byte value = used ? Byte(7 + i * (2 * channel + 1) + slot * 13) : 0;
                table.native[4*i + channel] = value;
                table.expected[54 + 4*i + channel] = channel == 3 ? 0 : value;
            }
        }
        for (Word big : {Word(0), Word(1)}) {
            auto input = table.native;
            if (big) for (size_t i = 0; i < 256; ++i)
                std::reverse(input.begin() + 4*i, input.begin() + 4*i + 4);
            require(encode(input.data(), input.size(), table.packet.data(), table.packet.size(), 10, big)
                    && table.packet == table.expected, "PAL8 BGR0 words or surrounding packet bytes differ");
        }
        table.packet.fill(0x59);
        const auto untouched = table.packet;
        require(!encode(table.native.data(), 1023, table.packet.data(), table.packet.size(), 10, 0)
                && table.packet == untouched, "short source palette changed the packet");
        require(!encode(table.native.data(), table.native.size(), table.packet.data(), 1077, 10, 0)
                && table.packet == untouched, "short palette destination changed the packet");
    }
    return video::batches(settings, count, [](size_t, Word) {}, [&](size_t slot) {
        auto &table = tables[slot];
        require(encode(table.native.data(), table.native.size(), table.packet.data(), table.packet.size(), 10, 0),
                "PAL8 map refused");
        return Word(table.packet[54 + 4 * ((slot * 31) % 256)]);
    });
}
