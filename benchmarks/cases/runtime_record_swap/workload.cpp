#include "bench.hpp"
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Word = std::uint64_t;
    const auto swap = reinterpret_cast<bool (*)(std::uint8_t *, std::size_t, Word, Word, Word,
                                                Word, Word, Word, Word *)>(symbol);
    const Word width = settings.shape == "eight" ? 8 : 16, rows = 64, base = 3, field = 4;
    std::vector<std::uint8_t> bytes(base + width * rows + 7);
    for (std::size_t i = 0; i < bytes.size(); ++i) bytes[i] = (settings.seed + 139 * i) & 255;
    auto expected = bytes;
    auto *a = expected.data() + base + width, *b = expected.data() + base + 37 * width;
    std::swap_ranges(a, a + width, b);
    Word field_value = 0, result = 0;
    for (Word k = 0; k < 4; ++k) field_value |= Word{a[field + k]} << (8 * k);
    require(swap(bytes.data(), bytes.size(), base, rows, width, 1, 37, field, &result) &&
            result == field_value && bytes == expected, "record swap changed padding, extent or field value");
    require(!swap(bytes.data(), bytes.size(), base, rows, width, 1, rows, field, &result) &&
            bytes == expected, "out-of-range exchange changed the buffer");
    return measure(settings, [&](Word i) {
        const Word left = (settings.seed + i) & 63, right = (left + 37) & 63;
        require(swap(bytes.data(), bytes.size(), base, rows, width, left, right, field, &result), "swap refused");
        return result;
    });
}
