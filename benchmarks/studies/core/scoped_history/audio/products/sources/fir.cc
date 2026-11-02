#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstring>
#include <limits>
#include <span>
#include <type_traits>

struct ReadPlane { const std::uint8_t *data; std::size_t size; };
struct WritePlane { std::uint8_t *data; std::size_t size; };
using Word = std::uint64_t;

struct Clock {
    Word index, frac, phases, denom, step, remainder, consumed;
    void tick() {
        index += step;
        frac += remainder;
        if (frac >= denom) { frac -= denom; ++index; }
        if (index >= phases) { consumed += index / phases; index %= phases; }
    }
};

template<class Sample, bool Big>
Sample load(const std::uint8_t *p) {
    using U = std::make_unsigned_t<Sample>;
    U word;
    std::memcpy(&word, p, sizeof word);
    if constexpr (Big != (std::endian::native == std::endian::big)) {
        if constexpr (sizeof word == 2) word = __builtin_bswap16(word);
        else word = __builtin_bswap32(word);
    }
    return std::bit_cast<Sample>(word);
}

template<class Sample, bool Big>
void store(std::uint8_t *p, Sample v) {
    auto bits = std::bit_cast<std::make_unsigned_t<Sample>>(v);
    if constexpr (Big != (std::endian::native == std::endian::big)) {
        if constexpr (sizeof bits == 2) bits = __builtin_bswap16(bits);
        else bits = __builtin_bswap32(bits);
    }
    std::memcpy(p, &bits, sizeof bits);
}

template<class S, bool Big>
std::int64_t convolve(std::span<const std::uint8_t> samples, std::span<const std::uint8_t> bank) {
    constexpr unsigned width = sizeof(S);
    Word even = width == 2 ? (1u << 14) : (1u << 29);
    Word odd = 0;
    auto product = [&](std::size_t pos) {
        return Word(std::int64_t(load<S, Big>(samples.data() + pos)) * load<S, Big>(bank.data() + pos));
    };
    std::size_t i = 0;
    for (; samples.size() - i >= 2 * width; i += 2 * width) {
        even += product(i);
        odd += product(i + width);
    }
    if (i < samples.size()) even += product(i);
    if constexpr (width == 2)
        return std::int64_t(std::bit_cast<std::int32_t>(std::uint32_t(even))) +
               std::bit_cast<std::int32_t>(std::uint32_t(odd));
    else
        return std::bit_cast<std::int64_t>(even + odd);
}

template<class S, bool Big>
void convert(Clock& clock, std::span<const std::uint8_t> input, std::span<const std::uint8_t> bank,
             std::span<std::uint8_t> dst, Word count, Word taps, Word stride, bool interpolate) {
    constexpr std::int64_t lo = std::numeric_limits<S>::min(), hi = std::numeric_limits<S>::max();
    constexpr unsigned width = sizeof(S), shift = width == 2 ? 15 : 30;
    for (Word i = 0; i < count; ++i) {
        auto samples = input.subspan(clock.consumed * width, taps * width);
        auto row = [&](Word r) { return convolve<S,Big>(samples, bank.subspan(r * stride * width, taps * width)); };
        std::int64_t sum = row(clock.index);
        if (interpolate) {
            Word delta = Word(row(clock.index + 1)) - Word(sum);
            if constexpr (width == 2) {
                std::int64_t signed_delta = std::bit_cast<std::int32_t>(std::uint32_t(delta));
                auto weighted = signed_delta * std::int64_t(clock.frac) / std::int64_t(clock.denom);
                sum = std::bit_cast<std::int32_t>(std::uint32_t(sum + weighted));
            } else {
                std::int64_t step = std::bit_cast<std::int64_t>(delta) / std::int64_t(clock.denom);
                sum = std::bit_cast<std::int64_t>(Word(sum) + Word(step) * clock.frac);
            }
        }
        store<S,Big>(dst.data() + i * width, static_cast<S>(std::clamp(sum >> shift, lo, hi)));
        clock.tick();
    }
}

extern "C" bool control_fir(ReadPlane input, ReadPlane bank, WritePlane output, Word count,
    Word taps, Word stride, Word phases, Word phase, Word fraction, Word denom, Word step,
    Word rem, Word linear, Word big, Word unit, Word logical, Word *used, Word *next, Word *tail) {
    constexpr Word max = std::numeric_limits<std::int32_t>::max();
    if ((unit != 2 && unit != 4) || count > max || taps == 0 || taps > stride || stride > max ||
        phases == 0 || phases > max || phase > max || denom > max || fraction >= denom ||
        rem >= denom || step > max || linear > 1 || big > 1 || logical > 1 || count > output.size/unit)
        return false;
    if (count == 0) { *used = 0; *next = phase; *tail = fraction; return true; }
    auto consumed = [&](Word n) { return (phase + n * step + (fraction + n * rem) / denom) / phases; };
    if (consumed(count - 1) + taps > input.size/unit || (!logical && consumed(count) > input.size/unit) ||
        (phases + linear) * stride > bank.size/unit) return false;
    Clock clock{phase % phases, fraction, phases, denom, step, rem, phase / phases};
    auto src = std::span(input.data, input.size), coeff = std::span(bank.data, bank.size);
    auto dst = std::span(output.data, output.size);
    if (unit == 2) {
        if (big) convert<std::int16_t,true>(clock, src, coeff, dst, count, taps, stride, linear);
        else convert<std::int16_t,false>(clock, src, coeff, dst, count, taps, stride, linear);
    } else {
        if (big) convert<std::int32_t,true>(clock, src, coeff, dst, count, taps, stride, linear);
        else convert<std::int32_t,false>(clock, src, coeff, dst, count, taps, stride, linear);
    }
    *used = clock.consumed; *next = clock.index; *tail = clock.frac;
    return true;
}
