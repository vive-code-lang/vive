// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace {
using Word = std::uint64_t;
using Entry = bool (*)(const Word *, std::size_t, Word *);
using Words = std::vector<Word>;

void check(Entry fn, Words words, std::optional<Word> expected) {
    const auto original = words;
    Word decision = UINT64_MAX;
    const bool ok = fn(words.data(), words.size(), &decision);
    bench::require(ok == expected.has_value() && decision == expected.value_or(UINT64_MAX) &&
                   words == original, "unexpected index-order decision, refusal or input write");
}

Words frame(Word width, unsigned kind) {
    Words words{width, width};
    for (Word i = 0; i < width; ++i) words.insert(words.end(), {1, i, (i & 1) ^ (kind == 1)});
    for (Word i = 0; i < width; ++i) words.insert(words.end(), {i, i & 1});
    if (kind == 2) words[3] = UINT64_MAX;
    if (kind == 3) words[3 + 3 * (width - 1)] = UINT64_MAX;
    return words;
}

struct Field { std::string name; Word direction; };
struct NamedOrder { std::vector<Field> query, index; };

NamedOrder names(const Words &words) {
    NamedOrder order;
    for (Word i = 0; i < words[0]; ++i) {
        const auto q = 2 + 3*i, k = 2 + 3*words[0] + 2*i;
        order.query.push_back({"field_" + std::to_string(words[q+1]), words[q+2]});
        order.index.push_back({"field_" + std::to_string(words[k]), words[k+1]});
    }
    return order;
}

Words pack(const NamedOrder &order) {
    std::unordered_map<std::string_view, Word> symbols;
    auto intern = [&](const Field &field) {
        return symbols.try_emplace(field.name, symbols.size()).first->second;
    };
    Words words{order.query.size(), order.index.size()};
    for (const auto &field : order.query) words.insert(words.end(), {1, intern(field), field.direction});
    for (const auto &field : order.index) words.insert(words.end(), {intern(field), field.direction});
    return words;
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto fn = reinterpret_cast<Entry>(symbol);
    const Word width = settings.shape == "two-fields" ? 2 : 16;
    const bool fresh = settings.shape == "pack-sixteen";
    require(settings.shape == "two-fields" || settings.shape == "sixteen-fields" || fresh, "unknown ordering shape");
    std::array<Words, 4> rows;
    std::array<NamedOrder, 4> named;
    for (unsigned i = 0; i < rows.size(); ++i) {
        rows[i] = frame(width, i);
        named[i] = names(rows[i]);
        const Word expected = i == 0 ? 1 : i == 1 ? 2 : 0;
        check(fn, rows[i], expected);
        check(fn, pack(named[i]), expected);
    }
    check(fn, {}, std::nullopt);
    check(fn, {0}, std::nullopt);
    check(fn, {0,0}, 0);
    check(fn, {1,0}, 0);
    check(fn, {1,1,2}, 0);
    check(fn, {1,1,1,3,0,3}, std::nullopt);
    check(fn, {1,1,1,2,0,3}, 0);  // The names differ before the missing direction is read.
    check(fn, {UINT64_MAX,UINT64_MAX,2}, 0);
    auto mixed = rows[0];
    mixed[4] ^= 1;
    check(fn, mixed, 0);
    Word result = 7;
    require(!fn(nullptr, 2, &result) && result == 7 && !fn(rows[0].data(), rows[0].size(), nullptr),
            "invalid copied word frame accepted");
    auto decide = [&](const Words &words) {
        Word value = 0;
        const bool ok = fn(words.data(), words.size(), &value);
        return value + ok;
    };
    if (fresh) return measure(settings, [&](Word i) { return decide(pack(named[i % named.size()])); });
    return measure(settings, [&](Word i) { return decide(rows[i % rows.size()]); });
}
