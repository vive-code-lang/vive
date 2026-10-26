#include <algorithm>
#include <cstdint>
#include <memory>
#include <utility>
#include <vector>

namespace {
using Word = std::uint64_t;
struct Owner {
    std::unique_ptr<Word[]> data;
    std::size_t len;
    explicit Owner(Word id) : data(new Word[2]{id, id ^ 90}), len(2) {}
};
struct Payload {
    Owner first;
    Word tag;
    Owner second;
    explicit Payload(Word id) : first(id), tag(id ^ 165), second(id + 71) {}
};

Word edit(Word n, Word mode, bool unordered) {
    std::vector<Payload> items;
    items.reserve(n);
    for (Word id = 0; id < n; ++id) items.emplace_back(id);
    for (Word i = 0; i < std::min<Word>(n, 64); ++i) {
        Word from = mode ? (i * 2654435761 + 109) & (n - 1) : 0;
        auto item = std::move(items[from]);
        if (unordered) {
            if (from != n - 1) items[from] = std::move(items.back());
            items.pop_back();
            items.push_back(std::move(item));
        } else {
            Word to = mode ? (i * 2246822507 + 24690) & (n - 1) : n - 1;
            items.erase(items.begin() + from);
            items.insert(items.begin() + to, std::move(item));
        }
    }
    Word h = 0;
    while (!items.empty()) {
        const auto& item = items.back();
        for (auto w : {item.first.data[0], item.first.data[1], item.tag,
                       item.second.data[0], item.second.data[1]}) h = h * 33 + w;
        items.pop_back();
    }
    return h;
}
}
extern "C" bool run_ordered_edits(Word n, Word mode, Word *out) {
    *out = edit(n, mode, false);
    return true;
}
extern "C" bool run_swap_edits(Word n, Word mode, Word *out) {
    *out = edit(n, mode, true);
    return true;
}
