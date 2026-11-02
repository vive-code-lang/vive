#pragma once
#include "bench.hpp"
#include <vector>

namespace map_mut {
using Word = std::uint64_t;
using Kernel = bool (*)(std::uint8_t *, std::size_t, Word, Word, Word, Word, Word, Word, Word *);
constexpr Word untouched = UINT64_MAX;

struct Case {
    std::string_view name;
    Word method;
    Word change;
    bool sparse;
    bool partial;
};

struct Image {
    std::vector<Word> words;
    Word seen = untouched;
    explicit Image(Word n) : words(2 * n + 2, untouched) {}
    std::uint8_t *data() { return reinterpret_cast<std::uint8_t *>(words.data() + 1); }
};

inline bool run(Kernel kernel, const Case &c, Word n, Word bytes, Image &image) {
    return kernel(image.data(), bytes, c.sparse ? 4 * n : n, n, 11, c.partial ? 16 : n + 1,
                  c.method, c.change, &image.seen);
}

inline void verify(Kernel kernel, const Case &c, Word n) {
    Image image(n);
    bench::require(run(kernel, c, n, n * 16, image), "mutable map iteration refused");
    const auto seen = c.partial ? std::min<Word>(16, n) : n;
    bench::require(image.seen == seen, "wrong mutable iteration length");
    std::vector<bool> visited(n);
    for (Word i = 0; i < seen; ++i) {
        const Word id = image.words[1 + i];
        bench::require(id < n && !visited[id], "mutable iteration repeated an entry");
        visited[id] = true;
    }
    for (Word i = seen; i < n; ++i)
        bench::require(image.words[1 + i] == untouched, "early close wrote an unvisited entry");
    for (Word i = 0; i < n; ++i)
        bench::require(image.words[1 + n + i] == (i ^ (visited[i] && c.change ? 512 : 256)),
                       "mutable iteration produced the wrong final value");
    bench::require(image.words.front() == untouched && image.words.back() == untouched,
                   "mutable iteration crossed the output window");
}

template<std::size_t N>
bench::Sample exercise(void *symbol, const bench::Settings &settings, const Case (&cases)[N]) {
    auto kernel = reinterpret_cast<Kernel>(symbol);
    for (const auto &c : cases) {
        if (c.name != settings.shape) continue;
        for (Word n : {0, 1, 7, 128}) verify(kernel, c, n);
        Image short_output(1);
        bench::require(!run(kernel, c, 1, 8, short_output) && short_output.seen == untouched &&
                       short_output.words[2] == untouched, "short output failed to preserve its boundary");
        constexpr Word n = 128;
        Image image(n);
        return bench::measure(settings, [&](Word) {
            bench::require(run(kernel, c, n, n * 16, image), "measured mutable iteration refused");
            return image.seen;
        });
    }
    throw std::invalid_argument("unknown mutable iteration history");
}
} // namespace map_mut
