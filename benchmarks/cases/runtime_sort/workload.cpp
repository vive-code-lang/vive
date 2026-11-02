#include "bench.hpp"
#include <array>
#include <vector>

namespace {
using Word = std::uint64_t;
using Record = std::array<std::uint8_t, 8>;
using Sort = bool (*)(std::uint8_t *, std::size_t, Word, Word, Word, Word *);
std::uint32_t key(const Record &r) {
    return r[4] | (std::uint32_t{r[5]} << 8) | (std::uint32_t{r[6]} << 16) | (std::uint32_t{r[7]} << 24);
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto sort = reinterpret_cast<Sort>(symbol);
    const auto shape = settings.shape;
    const std::size_t n = shape.substr(shape.find('-') + 1) == "6" ? 6 : 256;
    // The original four six-row runs used FFmpeg input. These fixtures preserve
    // its row width, key offset, unsigned comparisons, padding and sort shapes.
    std::vector<Record> input(n);
    for (std::uint32_t i = 0; i < n; ++i) {
        std::uint32_t rank = i;
        if (shape.find("descending") == 0) rank = n - 1 - i;
        if (shape.find("permuted") == 0) rank = (137 * i) % n;
        if (shape.find("tied") == 0) rank = i % 2;
        if (shape.find("high") == 0) rank = i % 2 ? UINT32_MAX - i : i;
        if (shape.find("almost") == 0) rank = i == 16 ? 231 : i == 231 ? 16 : i;
        input[i] = {static_cast<std::uint8_t>(i), static_cast<std::uint8_t>(i ^ 17),
                    static_cast<std::uint8_t>(settings.seed + i), static_cast<std::uint8_t>(i ^ 240),
                    static_cast<std::uint8_t>(rank), static_cast<std::uint8_t>(rank >> 8),
                    static_cast<std::uint8_t>(rank >> 16), static_cast<std::uint8_t>(rank >> 24)};
    }
    auto run = [&](std::vector<Record> &data) {
        Word comparisons = 0;
        return sort(reinterpret_cast<std::uint8_t *>(data.data()), n * 8, 0, n, 8, &comparisons);
    };
    auto checked = input;
    require(run(checked) && std::is_sorted(checked.begin(), checked.end(),
            [](const Record &a, const Record &b) { return key(a) < key(b); }), "record offsets out of order");
    require(std::is_permutation(checked.begin(), checked.end(), input.begin()), "sort damaged record bytes");
    if (!settings.calls) return {0, 0};

    // Refill outside the clock. Each batch contains independent copies, so the
    // sorted fast path cannot replace the requested history on later calls.
    constexpr Word batch = 32;
    std::array<std::vector<Record>, batch> copies;
    Word elapsed = 0, digest = 0;
    for (Word start = 0; start < settings.calls; start += batch) {
        const Word count = std::min(batch, settings.calls - start);
        for (Word i = 0; i < count; ++i) copies[i] = input;
        const auto begin = std::chrono::steady_clock::now();
        for (Word i = 0; i < count; ++i) require(run(copies[i]), "record sort refused");
        const auto end = std::chrono::steady_clock::now();
        elapsed += std::chrono::duration_cast<std::chrono::nanoseconds>(end - begin).count();
        for (Word i = 0; i < count; ++i)
            for (const Record &row : copies[i]) digest = 33 * digest + key(row);
    }
    return {elapsed, digest};
}
