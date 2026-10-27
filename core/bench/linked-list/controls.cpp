#include <cstdint>
#include <iterator>
#include <list>
#include <memory>

namespace {
using Word = std::uint64_t;
struct Payload {
    std::unique_ptr<Word[]> data;
    std::size_t len;
    explicit Payload(Word i) : data(new Word[2]{i, i ^ 90}), len(2) {}
};
using List = std::list<Payload>;

Word fold(Word h, const Payload& value) { return (h*33+value.data[0])*33+value.data[1]; }
void fill(List& list, Word start, Word end, Word mode) {
    for (Word i = start; i < end; ++i) {
        if ((i & mode) == 0) list.emplace_back(i); else list.emplace_front(i);
    }
}
Word pop(List& list, bool back, Word h) {
    h = fold(h, back ? list.back() : list.front());
    if (back) list.pop_back(); else list.pop_front();
    return h;
}
void visit(Word& h, Payload& item) {
    h = fold(h, item);
    item.data[1] ^= 7;
}
}

extern "C" bool run_list_ends(Word n, Word mode, Word *out) {
    List list;
    Word h = 0;
    fill(list, 0, n, mode);
    for (Word i = 0; i < n/2; ++i) h = pop(list, i & 1, h);
    fill(list, n, n+n/2, mode);
    if (list.size() != n) return false;
    if (!mode) {
        for (auto& item : list) visit(h, item);
    } else {
        for (auto it = list.rbegin(); it != list.rend(); ++it) visit(h, *it);
    }
    for (Word i = 0; i < n; ++i) h = pop(list, (i & 1) ^ mode, h);
    *out = h;
    return true;
}

extern "C" bool run_list_transfer(Word n, Word mode, Word *out) {
    List list;
    Word h = 0;
    fill(list, 0, n, 0);
    Word at = mode ? n-n/4 : n/4;
    for (int i = 0; i < 3; ++i) {
        auto middle = at <= n/2 ? std::next(list.begin(), at) : std::prev(list.end(), n-at);
        if (at != 0 && at != n) list.splice(list.begin(), list, middle, list.end());
        if (!list.empty()) h = fold(h, list.front());
    }
    if (list.size() != n) return false;
    while (!list.empty()) h = pop(list, false, h);
    *out = h;
    return true;
}

extern "C" bool run_list_iterate(Word n, Word mode, Word* out) {
    List list;
    fill(list,0,n,0);
    for (Word i=0;i<n/4;++i) {
        auto value=std::move(list.front());
        list.pop_front();
        list.push_back(std::move(value));
    }
    Word h=7;
    if (mode>0 && mode<4) {
        for (Word pass=0;pass<(mode==1?1:16);++pass) {
            auto front=list.cbegin(), back=list.cend();
            Word left=list.size();
            for (Word i=0;left;++i) {
                const auto& value=mode==3 && (i&1) ? *--back : *front++;
                h=fold(h,value)*33+--left;
            }
        }
    } else if (mode>=4) {
        auto take=[&](bool back) {
            h=fold(h,back?list.back():list.front())*33+list.size()-1;
            if (back) list.pop_back(); else list.pop_front();
        };
        for (Word i=0;i<(mode==4?n:n/4);++i) take(i&1);
        if (mode==6) while (!list.empty()) take(true);
    }
    *out=h;
    return true;
}
