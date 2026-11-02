// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
#include <algorithm>
#include <array>
#include <charconv>
#include <cstring>
#include <vector>
using Word = std::uint64_t;
using Byte = std::uint8_t;

struct TextShape {
    std::string_view action, input;
    std::size_t bytes;
};
inline TextShape text_shape(std::string_view text) {
    auto a = text.find('/'), b = text.rfind('/');
    std::size_t n = 0;
    std::from_chars(text.data()+b+1,text.data()+text.size(),n);
    return {text.substr(0,a),text.substr(a+1,b-a-1),n};
}

template<std::size_t N>
unsigned text_index(std::string_view needle, const std::array<std::string_view,N> &choices) {
    auto at = std::find(choices.begin(), choices.end(), needle);
    bench::require(at != choices.end(),"unknown text input");
    return unsigned(at-choices.begin());
}

template<class Operation, class Clock, class Check>
bench::Sample marked_text(const bench::Settings &settings, Operation operation, Clock clock, Check check) {
    Word value = operation();
    check(value);
    if (settings.calls == 0) return {0,0};
    clock(UINT64_MAX-1);
    Word checksum = 0;
    for (Word i = 0; i < settings.calls; ++i) checksum += (value = operation());
    auto elapsed = clock(UINT64_MAX);
    check(value);
    return {elapsed, checksum};
}

inline std::string repeated(std::string_view piece, std::size_t n) {
    std::string text;
    text.reserve(n * piece.size());
    for (std::size_t i=0; i<n; ++i) text += piece;
    return text;
}

inline Word read_word(const Byte *frame, unsigned index) {
    Word word = 0;
    for (unsigned i=0; i<8; ++i) word |= Word(frame[index*8+i]) << (8*i);
    return word;
}
inline void check_destination(const std::vector<Byte> &frame, unsigned header, std::string_view expected,
                              std::size_t original, std::size_t spare) {
    auto capacity = read_word(frame.data(),2);
    bench::require(read_word(frame.data(),0) == 0 && read_word(frame.data(),1) == expected.size()
                   && capacity >= expected.size(), "incorrect destination header");
#ifdef __linux__
    // The original Linux controls report identical logical capacity above the SSO range.
    if (original >= 32) {
        Word initial = original+spare;
        Word wanted = expected.size() <= initial ? initial : std::max<Word>(2*initial,expected.size());
        bench::require(capacity == wanted, "incorrect retained or grown destination capacity");
    }
#else
    (void)original; (void)spare;
#endif
    bench::require(std::memcmp(frame.data()+header,expected.data(),expected.size()) == 0,
                   "incorrect destination bytes");
}
