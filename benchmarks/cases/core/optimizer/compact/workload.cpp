#include "bench.hpp"
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

namespace {
using Word = std::uint64_t;
using Compact = bool (*)(const Word *, std::size_t, Word *);
using Words = std::vector<Word>;

Word mix(Word value) {
    value = (value ^ (value >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    value = (value ^ (value >> 27)) * UINT64_C(0x94d049bb133111eb);
    return value ^ (value >> 31);
}

Words corpus(Word seed, Word span) {
    constexpr Word count = 4096;
    Words words{count};
    words.reserve(count + 1);
    while (words.size() <= count) {
        seed += UINT64_C(0x9e3779b97f4a7c15);
        const Word length = 1 + mix(seed ^ UINT64_C(0xd1b54a32d192ed03)) % span;
        words.insert(words.end(), std::min<Word>(length, count + 1 - words.size()), mix(seed));
    }
    return words;
}

// Read the original runs backwards, without building an in-place compacted prefix.
std::optional<Word> oracle(const Words &words) {
    if (words.empty() || words.front() > words.size() - 1) return std::nullopt;
    Words reversed;
    for (auto index = words.front(); index > 0;) {
        const Word value = words[index];
        reversed.push_back(value);
        do { --index; } while (index && words[index] == value);
    }
    Word digest = reversed.size();
    for (Word value : reversed) digest = (digest * 33) ^ value;
    return digest;
}

void verify(Compact compact, const Words &original, std::optional<Word> expected) {
    Words input = original;
    constexpr Word sentinel = UINT64_C(0x5e8323a97046d1f8);
    Word digest = sentinel;
    const bool ok = compact(input.data(), input.size(), &digest);
    bench::require(ok == expected.has_value(), "wrong compaction outcome");
    bench::require(digest == expected.value_or(sentinel), "wrong digest or write on refusal");
    bench::require(input == original, "compaction modified the caller's buffer");
}
} // namespace

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto compact = reinterpret_cast<Compact>(symbol);
    require(settings.shape == "mixed" || settings.shape == "long", "unknown compaction shape");
    const Words words = corpus(settings.seed, settings.shape == "mixed" ? 7 : 127);
    verify(compact, words, oracle(words));
    for (const Words &edge : {Words{}, Words{0, UINT64_MAX}, Words{1, UINT64_MAX},
                              Words{7, 7, 7, 2, 7, 7, 9, 9, UINT64_MAX},
                              Words{3, 1, 2}, Words{UINT64_MAX, 1, 2}})
        verify(compact, edge, oracle(edge));
    Word untouched = UINT64_MAX;
    require(!compact(nullptr, 1, &untouched) && untouched == UINT64_MAX, "null input was accepted or wrote a digest");
    require(!compact(words.data(), words.size(), nullptr), "null result was accepted");

    return measure(settings, [&](Word) {
        Word digest;
        require(compact(words.data(), words.size(), &digest), "compaction refused the timed input");
        return digest;
    });
}
