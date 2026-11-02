// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <string>
#include <string_view>
using Word = std::uint64_t;
using Byte = std::uint8_t;
extern "C" bool vive_text_mark(Word, Word), vive_text_elapsed(Word, Word *);

inline void text_mark(Word phase) {
    if (!vive_text_mark(phase, 0)) std::abort();
}
inline bool text_boundary(std::string_view text, std::size_t at) {
    return at == text.size() || (at < text.size() && (static_cast<Byte>(text[at]) & 0xc0) != 0x80);
}
inline Byte ascii_case(Byte byte, bool upper) {
    const Byte low = upper ? 'a' : 'A';
    return static_cast<Byte>(byte - low) < 26 ? byte ^ 32 : byte;
}
inline Word text_digest(std::string_view text) {
    Word digest = 1;
    for (Byte byte : text) digest = digest * 33 + byte;
    return digest;
}
inline void frame_word(Byte *frame, std::size_t index, Word word) {
    for (unsigned i = 0; i < 8; ++i) frame[index * 8 + i] = Byte(word >> (8*i));
}
