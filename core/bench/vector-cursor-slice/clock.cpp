#include <array>
#include <cstdint>
#include <memory>
#include <span>
#include <utility>
#include <vector>

namespace {
using Word = std::uint64_t;
using Payload = std::array<Word, 2>;
using Owner = std::unique_ptr<Payload>;

Word tag(Word value) { return value; }
Word tag(const Owner &owner) { return (*owner)[0]; }

template<class Make>
Word lifecycle(Word n, Word mode, Make make) {
    std::vector<decltype(make(0))> items;
    items.reserve(n);
    for (Word i = 0; i < n; ++i) items.push_back(make(i * 2654435761 + 97));
    Word h = 7;
    auto mix = [&](Word value) { h = h * 33 + value; };
    if (mode != 0) {
        Word first = 0, last = n;
        if (mode == 4) {
            first = n / 4;
            last = n - first;
        } else if (mode == 5) {
            last = n / 2;
        } else if (mode == 6) {
            first = last = n / 2;
        }
        auto unread = std::span(items).subspan(first, last - first);
        for (Word step = 0;; ++step) {
            mix(unread.size());
            if (unread.empty()) break;
            if (mode != 1 && mode != 3) {
                mix(tag(unread.front()));
                mix(tag(unread.back()));
            }
            if (mode == 5 && step == 1) break;
            bool back = (mode == 2 || mode == 4) && step % 2;
            auto item = std::move(back ? unread.back() : unread.front());
            unread = back ? unread.first(unread.size() - 1) : unread.subspan(1);
            mix(tag(item));
        }
        if (mode == 1 || mode == 2) return h;
        items.erase(items.begin() + first, items.begin() + last);
    }
    mix(items.size());
    while (!items.empty()) {
        mix(tag(items.back()));
        items.pop_back();
    }
    return h;
}
}

extern "C" bool run_cursor_word(Word n, Word mode, Word *out) {
    *out = lifecycle(n, mode, [](Word x) { return x; });
    return true;
}

extern "C" bool run_cursor_owner(Word n, Word mode, Word *out) {
    *out = lifecycle(n, mode, [](Word x) { return std::make_unique<Payload>(Payload{x, x ^ 90}); });
    return true;
}
