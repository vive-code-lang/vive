// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "byte_abi.hpp"
#include <cstring>
#include <string_view>

namespace {
using Byte = std::uint8_t;
using Word = std::uint64_t;

unsigned extra(Word value) {
    return value < 24 ? 0 : value <= UINT8_MAX ? 1 : value <= UINT16_MAX ? 2 : value <= UINT32_MAX ? 4 : 8;
}

bool fits(std::size_t &room, Word value, std::size_t payload) {
    const auto head = 1 + extra(value);
    if (room < head || room - head < payload) return false;
    room -= head + payload;
    return true;
}

bool utf8(const Byte *text, std::size_t len) {
    for (std::size_t i = 0; i < len;) {
        const auto first = text[i++];
        if (first < 128) continue;
        if (first < 0xc2 || first > 0xf4) return false;
        const unsigned tails = first < 0xe0 ? 1 : first < 0xf0 ? 2 : 3;
        if (len - i < tails) return false;
        const auto second = text[i];
        if ((first == 0xe0 && second < 0xa0) || (first == 0xed && second >= 0xa0) ||
            (first == 0xf0 && second < 0x90) || (first == 0xf4 && second >= 0x90)) return false;
        for (unsigned j = 0; j < tails; ++j) if ((text[i++] & 0xc0) != 0x80) return false;
    }
    return true;
}

struct Writer {
    Byte *p;
    void bytes(const void *data, std::size_t len) {
        if (len) { std::memcpy(p, data, len); p += len; }
    }
    void literal(std::string_view s) { bytes(s.data(), s.size()); }
    void head(unsigned major, Word value) {
        const auto width = extra(value);
        const unsigned tag = width == 0 ? value : width == 1 ? 24 : width == 2 ? 25 : width == 4 ? 26 : 27;
        *p++ = (major << 5) | tag;
        for (unsigned i = width; i; --i) *p++ = value >> (8 * (i - 1));
    }
    bool text(const Byte *data, std::size_t len) {
        if (!utf8(data, len)) return false;
        head(3, len); bytes(data, len); return true;
    }
};
}

extern "C" bool cpp_db_lww_field(const Byte *field, std::size_t f, const Byte *version, std::size_t v,
                                 const Byte *data, std::size_t n, Word priority,
                                 Byte *output, std::size_t room, Word *written) {
    auto input = [&](const Byte *p, std::size_t len) {
        return byte_abi::with_result(p, len, written) && byte_abi::disjoint(p, len, output, room);
    };
    if (!byte_abi::with_result(output, room, written) || !input(field, f) || !input(version, v) || !input(data, n))
        return false;
    if (room < 57) return false;
    room -= 57;
    if (!fits(room, n, n) || !fits(room, priority, 0) || !fits(room, f, f) || !fits(room, v, v)) return false;
    Writer w{output};
    w.literal("\xa1\x65" "delta" "\xa1\x63" "lww" "\xa4\x64" "data");
    w.head(2, n); w.bytes(data, n);
    w.literal("\x68" "priority"); w.head(0, priority);
    w.literal("\x69" "fieldName");
    if (!w.text(field, f)) return false;
    w.literal("\x73" "collectionVersionID");
    if (!w.text(version, v)) return false;
    *written = w.p - output;
    return true;
}
