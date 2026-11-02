#include "bench.hpp"
#include <array>
#include <cstddef>
#include <vector>

namespace {
using Word = std::uint64_t;
using Byte = std::uint8_t;
using Kernel = bool (*)(const Byte *, std::size_t, Byte *, std::size_t, Word, Word, Word, Word, Word, Word *);
constexpr Word sentinel = UINT64_C(0xd48a7ec219bf6035);
const std::array<std::array<Word, 6>, 3> patterns{{
    {0, UINT64_MAX, UINT64_C(1) << 63, UINT64_C(0x5432109876543210), 1, 42},
    {0x7f800001, 0xffc01234, 0x80000000, 1, 0x7f800000, 0xff800000},
    {UINT64_C(0x7ff0000000000001), UINT64_C(0xfff8123456789abc), UINT64_C(1) << 63, 1,
     UINT64_C(0x7ff0000000000000), UINT64_C(0xfff0000000000000)}
}};
} // namespace

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto kernel = reinterpret_cast<Kernel>(symbol);
    const Word kind = settings.shape == "word" ? 0 : (settings.shape == "f32" ? 1 : 2);
    require(settings.shape == "word" || settings.shape == "f32" || settings.shape == "f64", "unknown scalar type");
    constexpr Word n = 4096, cap = 6144, first = 1024, end = 3072;
    std::vector<Word> original(n);
    for (Word i = 0; i < n; ++i) original[i] = patterns[kind][(i + settings.seed % 6) % 6];
    auto input = original;
    std::vector<Word> output(cap + 2, sentinel);
    auto call = [&](Word capacity, Word lo, Word hi, Word &result) {
        return kernel(reinterpret_cast<const Byte *>(input.data()), n * 8,
                      reinterpret_cast<Byte *>(output.data() + 1), cap * 8, kind, n, capacity, lo, hi, &result);
    };
    auto check = [&](Word capacity, Word lo, Word hi, bool copied) {
        std::fill(output.begin(), output.end(), sentinel);
        std::vector<Word> expected(cap + 2, sentinel);
        std::copy(original.begin(), original.end(), expected.begin() + 1);
        if (copied) std::copy(original.begin() + lo, original.begin() + hi, expected.begin() + 1 + n);
        Word result = sentinel;
        require(call(capacity, lo, hi, result), "scalar buffer lifecycle refused");
        require(result == ((n + (copied ? hi - lo : 0)) * 2 + copied), "wrong append outcome or length");
        require(output == expected && input == original, "scalar bits, padding or input changed");
    };
    check(cap, first, end, true);
    check(n, first, end, false);
    check(cap, end, first, false);
    if (kind == 1) {
        input.front() = UINT64_C(1) << 40;
        std::fill(output.begin(), output.end(), sentinel);
        Word result = sentinel;
        require(!call(cap, first, end, result) && result == sentinel &&
                std::all_of(output.begin(), output.end(), [](Word w) { return w == sentinel; }),
                "out-of-width binary32 bits were accepted or wrote output");
        input.front() = original.front();
    }
    return measure(settings, [&](Word) {
        Word result;
        require(call(cap, first, end, result), "scalar append refused");
        return result + output[n + 1] + output[cap];
    });
}
