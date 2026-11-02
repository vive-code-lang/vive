// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "views.hpp"
#include <algorithm>
#include <bit>
#include <charconv>
#include <cstring>

using format::Byte;
using format::Word;

static bool field(Byte *dst, std::size_t capacity, std::size_t &at, std::int64_t value, unsigned width) {
    char text[32];
    const char *end = std::to_chars(text, text + sizeof(text), value).ptr;
    const auto length = static_cast<std::size_t>(end - text);
    const auto pad = width > length ? width - length : 0;
    const auto spaces = std::min(pad, capacity - at);
    if (spaces) std::memset(dst + at, ' ', spaces);
    at += spaces;
    if (spaces != pad) return false;
    const char *digits = text;
    if (value < 0) {
        if (at == capacity) return false;
        dst[at++] = '-';
        ++digits;
    }
    const auto count = static_cast<std::size_t>(end - digits);
    if (count > capacity - at) return false;
    std::memcpy(dst + at, digits, count);
    at += count;
    if (capacity - at < 2) return false;
    dst[at++] = ',';
    dst[at++] = ' ';
    return true;
}

extern "C" bool cpp_checksum_prefix(Byte *dst, std::size_t capacity, Word stream, Word dts,
                                    Word pts, Word duration, Word size, Word *written) {
    if (!format::admit(format::write(dst, capacity), format::out(written))) return false;
    std::size_t at = 0;
    const auto index = std::bit_cast<std::int32_t>(static_cast<std::uint32_t>(stream));
    const auto bytes = std::bit_cast<std::int32_t>(static_cast<std::uint32_t>(size));
    if (!field(dst,capacity,at,index,0) || !field(dst,capacity,at,std::bit_cast<std::int64_t>(dts),10) ||
        !field(dst,capacity,at,std::bit_cast<std::int64_t>(pts),10) ||
        !field(dst,capacity,at,std::bit_cast<std::int64_t>(duration),8) || !field(dst,capacity,at,bytes,8))
        return false;
    *written = at;
    return true;
}
