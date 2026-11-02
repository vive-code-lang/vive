// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "batches.hpp"
#include <array>
#include <vector>

using Byte = std::uint8_t;
using Word = std::uint64_t;
using Rows = bool (*)(const Byte *, size_t, const Byte *, size_t, Byte *, size_t,
                      Word, Word, Word, Word, Word, Word, Word);
constexpr size_t height = 8, active = 641 * 3, wire_stride = 1924, pitch = 1952;
struct Image {
    std::vector<Byte> frame = std::vector<Byte>(height * pitch);
    std::vector<Byte> packet = std::vector<Byte>(height * wire_stride + 7, 0xb3);
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto encode = reinterpret_cast<Rows>(symbol);
    std::array<Image, 8> images;
    auto call = [&](Image &image, size_t split, bool reverse, size_t capacity) {
        return encode(image.frame.data(), split, image.frame.data() + split, image.frame.size() - split,
                      image.packet.data(), capacity, reverse ? (height - 1) * pitch : 0,
                      reverse ? Word(0) - pitch : pitch, split, active, wire_stride, height, 0);
    };
    for (size_t slot = 0; slot < images.size(); ++slot) {
        auto &image = images[slot];
        for (size_t i = 0; i < image.frame.size(); ++i) image.frame[i] = Byte(i * 11 + i / pitch + slot * 17);
        for (bool reverse : {false, true}) {
            auto expected = image.packet;
            for (size_t y = 0; y < height; ++y) {
                const size_t source_row = reverse ? y : height - 1 - y;
                std::copy_n(image.frame.data() + source_row * pitch, active, expected.data() + y * wire_stride);
                expected[y * wire_stride + active] = 0;
            }
            require(call(image, 4 * pitch, reverse, image.packet.size()) && image.packet == expected,
                    "split or reversed BGR24 source changed active pixels, padding or packet suffix");
        }
        const auto untouched = image.packet;
        require(!call(image, image.frame.size(), false, height * wire_stride - 1) && image.packet == untouched,
                "short BGR24 packet changed state");
    }
    return video::batches(settings, images.size(), [](size_t, Word) {}, [&](size_t slot) {
        auto &image = images[slot];
        require(call(image, image.frame.size(), false, image.packet.size()), "BGR24 row encoding refused");
        return Word(image.packet[slot * wire_stride]);
    });
}
