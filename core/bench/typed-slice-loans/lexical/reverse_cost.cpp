#include <algorithm>
#include <cstdint>
#include <memory>
#include <vector>

using Word = std::uint64_t;
extern "C" bool reverse_start(Word), reverse_stop(Word);

template<class T>
static bool reverse(std::vector<T> &items, Word cut, Word both) {
    reverse_start(both);
    bool fits=cut<=items.size();
    if (fits) {
        auto mid=items.begin()+cut;
        std::reverse(items.begin(),mid);
        if (both) std::reverse(mid,items.end());
    }
    reverse_stop(both);
    return fits;
}
extern "C" bool vive_reverse_words(Word n, Word cut, Word both, Word *out) {
    std::vector<Word> items;
    items.reserve(n);
    for (Word i=1; i<=n; ++i) items.push_back(i);
    if (!reverse(items,cut,both)) return false;
    Word h=7;
    for (auto it=items.rbegin(); it!=items.rend(); ++it) h=h*33+*it;
    *out=h;
    return true;
}
extern "C" bool vive_reverse_boxes(Word n, Word cut, Word both, Word *out) {
    std::vector<std::unique_ptr<Word>> items;
    items.reserve(n);
    for (Word i=1; i<=n; ++i) items.emplace_back(std::make_unique<Word>(i));
    if (!reverse(items,cut,both)) return false;
    Word h=7;
    for (auto it=items.rbegin(); it!=items.rend(); ++it) h=h*33+**it;
    *out=h;
    return true;
}
