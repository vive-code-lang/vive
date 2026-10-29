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
#ifdef MATCHED_OWNER
struct Box {
    std::unique_ptr<Word[]> data;
    std::size_t size;
};
static_assert(sizeof(Box) == 2 * sizeof(Word));
static Box boxed(Word value) {
    const std::size_t size = 1 + (value & 3);
    auto data = std::make_unique<Word[]>(size);
    data[size-1] = value;
    return {std::move(data), size};
}
static Word value(const Box &cell) { return cell.data[cell.size-1]; }
#else
using Box = std::unique_ptr<Word>;
static Box boxed(Word value) { return std::make_unique<Word>(value); }
static Word value(const Box &cell) { return *cell; }
#endif

extern "C" bool vive_reverse_boxes(Word n, Word cut, Word both, Word *out) {
    std::vector<Box> items;
    items.reserve(n);
    for (Word i=1; i<=n; ++i) items.push_back(boxed(i));
    if (!reverse(items,cut,both)) return false;
    Word h=7;
    for (auto it=items.rbegin(); it!=items.rend(); ++it) h=h*33+value(*it);
    *out=h;
    return true;
}
