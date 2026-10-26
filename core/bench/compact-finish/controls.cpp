#include <cstdint>
#include <memory>
#include <vector>

namespace {
using Word = std::uint64_t;
struct Pair {
    std::unique_ptr<Word[]> data;
    std::size_t len;
};
template<class Make, class Fold>
bool finish(Word n, Word mode, Word *out, Make make, Fold fold) {
    std::vector<decltype(make(0))> items;
    items.reserve(n);
    for (Word i = 0; i < n; ++i) items.push_back(make(i));
    Word cut = mode == 3 ? n : n / 4 * mode;
    items.erase(items.begin(), items.begin() + cut);
    Word h = items.size();
    while (!items.empty()) {
        h = fold(h, items.back());
        items.pop_back();
    }
    *out = h;
    return true;
}
}
extern "C" bool run_finish_words(Word n, Word mode, Word *out) {
    return finish(n, mode, out, [](Word x) { return x; },
                  [](Word h, Word x) { return h * 33 + x; });
}
extern "C" bool run_finish_owners(Word n, Word mode, Word *out) {
    return finish(n, mode, out, [](Word x) { return Pair{std::unique_ptr<Word[]>(new Word[2]{x, x ^ 90}), 2}; },
                  [](Word h, const Pair& x) { return (h * 33 + x.data[0]) * 33 + x.data[1]; });
}
