// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>

using B = std::uint8_t;
using U = std::uint32_t;
using W = std::uint64_t;
extern "C" const B audio_wv_exp[256], audio_wv_log[256];

namespace {
struct EndOfStream {};
struct Reader {
    const B *data;
    size_t bytes;
    W pos = 0;

    W peek() const {
        W word = 0;
        const size_t at = pos / 8;
        if (bytes - at >= 8) {
            std::memcpy(&word, data + at, 8);
        } else {
            for (size_t i = at; i < bytes; ++i) word |= W(data[i]) << (8 * (i - at));
        }
        return word >> (pos % 8);
    }
    U take(unsigned width) {
        if (width > bytes * 8 - pos) throw EndOfStream{};
        const U value = U(peek() & ((W(1) << width) - 1));
        pos += width;
        return value;
    }
    U unary() {
        const W inverted = ~peek();
        const W ones = inverted ? unsigned(__builtin_ctzll(inverted)) : 64;
        const W room = bytes * 8 - pos;
        if (ones >= 33) { pos += 33; return 33; }
        if (ones == room) { pos += room; throw EndOfStream{}; }
        pos += ones + 1;
        return U(ones);
    }
    U run(U prefix) {
        if (prefix < 2) return prefix;
        if (prefix >= 32) throw EndOfStream{};
        return (U(1) << (prefix - 1)) | take(prefix - 1);
    }
    U tail(U maximum) {
        if (!maximum) return 0;
        const unsigned width = 31 - unsigned(__builtin_clz(maximum));
        const U cutoff = U((W(1) << (width + 1)) - maximum - 1);
        const U prefix = take(width);
        return prefix < cutoff ? prefix : prefix * 2 - cutoff + take(1);
    }
};

U decay(U level) { return U(std::int32_t(level + 128) >> 8); }
U logarithm(U x) {
    if (x < 2) return x << 8;
    x += x >> 9;
    const unsigned bits = x ? 32 - unsigned(__builtin_clz(x)) : 1;
    const U index = bits < 9 ? x << (9 - bits) : x >> (bits - 9);
    return (bits << 8) + audio_wv_log[index & 255];
}
U exp2(U x) {
    const int value = std::int16_t(x);
    const unsigned magnitude = unsigned(value < 0 ? -value : value), shift = magnitude >> 8;
    if (shift > 31) return 0x80000000u;
    U result = 256 + audio_wv_exp[magnitude & 255];
    result = shift <= 9 ? result >> (9 - shift) : result << (shift - 9);
    return value < 0 ? U(0) - result : result;
}
U median(U &raw, unsigned i, bool increase) {
    const U threshold = U((std::int32_t(raw) >> 4) + 1);
    const unsigned d = 128 >> i;
    const auto step = std::int32_t(raw + d - (increase ? 0 : 2)) / int(d);
    raw += U(step) * (increase ? U(5) : U(-2));
    return threshold;
}

U residual(Reader &r, std::array<U,17> &s, unsigned channel, bool hybrid) {
    U *ch = &s[7 * channel];
    if (s[0] < 2 && s[7] < 2 && !s[14] && !s[15]) {
        if (s[16]) {
            --s[16];
        } else {
            s[16] = r.run(r.unary());
            if (s[16]) {
                std::fill_n(s.data(), 3, 0);
                std::fill_n(s.data() + 7, 3, 0);
            }
        }
        if (s[16]) { ch[3] -= decay(ch[3]); return 0; }
    }
    U symbol = 0;
    if (s[14]) {
        s[14] = 0;
    } else {
        U prefix = r.unary();
        if (prefix == 16) prefix += r.run(r.unary());
        symbol = (prefix >> 1) + s[15];
        s[15] = prefix & 1;
        s[14] = s[15] ^ 1;
    }
    if (hybrid) {
        if (ch[5] > UINT32_MAX - ch[6]) throw EndOfStream{};
        ch[5] += ch[6];
        const int log_limit = std::int32_t(decay(ch[3]) - (ch[5] >> 16) + 256);
        ch[4] = log_limit > 0 ? exp2(U(log_limit)) : 0;
    }
    U base = 0, span = 0;
    for (unsigned i = 0; i <= std::min(symbol, U(2)); ++i) {
        const U width = median(ch[i], i, symbol > i);
        if (i == 2) base += (symbol - 2) * width;
        else if (symbol > i) base += width;
        span = width - 1;
    }
    U value;
    if (!ch[4]) {
        value = base + r.tail(span);
        if (r.pos >= r.bytes * 8) throw EndOfStream{};
    } else {
        for (;;) {
            value = (2 * base + span + 1) >> 1;
            if (std::int32_t(span) <= std::int32_t(ch[4])) break;
            if (r.take(1)) { span -= value - base; base = value; }
            else span = value - base - 1;
        }
    }
    const U sign = r.take(1);
    if (hybrid) ch[3] += logarithm(value) - decay(ch[3]);
    return sign ? ~value : value;
}
}

extern "C" bool cpp_audio_wv_entropy(const B *src, size_t size, B *entropy, size_t state_size,
    B *dst, size_t capacity, W count, W stereo, W hybrid, W *completed, W *cursor, W *status) {
    if (stereo > 1 || hybrid > 1 || stereo + hybrid > 1 || state_size < 68 ||
        count > 0x3fffffff || capacity < count * 4) return false;
    std::array<U,17> state;
    std::memcpy(state.data(), entropy, sizeof(state));
    Reader r{src, size};
    W i = 0, why = 0;
    try {
        for (; i < count; ++i) {
            const U value = residual(r, state, unsigned(i & stereo), hybrid);
            std::memcpy(dst + 4*i, &value, 4);
        }
    } catch (EndOfStream &) {
        why = r.pos < size * 8 ? 1 : 3;
    }
    std::memcpy(entropy, state.data(), sizeof(state));
    *completed = i; *cursor = r.pos; *status = why;
    return true;
}
