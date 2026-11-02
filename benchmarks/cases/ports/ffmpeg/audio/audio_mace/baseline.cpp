// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
using B=std::uint8_t;
using W=std::uint64_t;
extern "C" const std::int16_t mace_outer[512], mace_middle[256];

namespace {
struct State { std::int16_t index, factor, older, previous, level; };
int clip(int x) { return x < -32768 ? -32767 : std::min(x, 32767); }
int delta(State &s, unsigned code, bool middle) {
    static constexpr int outer_step[] = {-13,8,76,222,222,76,8,-13};
    static constexpr int inner_step[] = {-18,140,140,-18};
    const unsigned half = middle ? 2 : 4;
    const int table_row = (s.index & 0x7f0) >> 4;
    const bool negative = code >= half;
    const unsigned column = negative ? 2*half - code - 1 : code;
    const int value = (middle ? mace_middle : mace_outer)[half*table_row + column];
    const int increment = (middle ? inner_step : outer_step)[code] - (s.index >> 5);
    s.index = std::max(0, int(std::int16_t(s.index + increment)));
    return negative ? -1-value : value;
}
void emit(B *&out, int x) {
    const B byte = B(unsigned(x) >> 8);
    *out++ = byte;
    *out++ = byte;
}
void decode_byte(State &s, B *&out, B byte, bool triple) {
    for (unsigned part=0; part<3; ++part) {
        const bool middle = part==1;
        const unsigned shift = middle ? 3 : (triple ? (part==0?0:5) : (part==0?5:0));
        const unsigned code = (byte >> shift) & (middle ? 3 : 7);
        int value = delta(s, code, middle);
        if (triple) {
            value = clip(value + s.level);
            s.level = std::int16_t(value - (value>>3));
            emit(out, value);
        } else {
            s.factor = std::int16_t(clip(s.factor + ((s.previous^value)>=0 ? 506 : -314)));
            value = clip(value + s.level);
            s.level = std::int16_t((value*s.factor)>>15);
            value >>= 1;
            const int difference = (s.older-value)>>2;
            emit(out, s.previous+s.older-difference);
            emit(out, s.previous+value+difference);
            s.older = s.previous;
            s.previous = std::int16_t(value);
        }
    }
}
}

extern "C" bool cpp_audio_mace(const B *src,size_t size,B *dst,size_t capacity,B *state,size_t state_size,
    W channels,W channel,W triple,W *samples) {
    if (channels<1 || channels>2 || channel>=channels || triple>1) return false;
    const size_t width = 1u << triple, group = channels*width, groups = size/group;
    if ((size && !groups) || state_size<10 || capacity<groups*12) return false;
    State s;
    std::memcpy(&s, state, 10);
    for (size_t g=0; g<groups; ++g)
        for (size_t j=0; j<width; ++j)
            decode_byte(s, dst, src[g*group + channel*width + j], triple);
    std::memcpy(state, &s, 10);
    *samples = groups*6;
    return true;
}
