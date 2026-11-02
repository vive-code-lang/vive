#include "mutation.hpp"
#include <numeric>
struct Resident {
    Word rank, id;
    std::unique_ptr<Word[]> payload;
    std::size_t length;
};
struct Projected {
    Word rank;
    std::size_t position;
    std::unique_ptr<Word[]> ticket;
    std::size_t length;
};
static Word rank_of(Word i, Word n, Word shape) {
    if (shape == 0) return i;
    if (shape == 1) return n-i;
    if (shape == 2) return (i*11939+17)%23;
    return shape == 3 ? 1 : std::min(i,n-i);
}

static bool cached(std::span<Resident> child, bool reverse, Word forbidden) {
    if (child.size()<2) return true;
    std::vector<Projected> keys;
    keys.reserve(child.size());
    for (std::size_t i=0; i<child.size(); ++i) {
        auto& item = child[i];
        if (item.id == forbidden) return false;
        Word tag = item.id+4096;
        keys.push_back({reverse ? ~item.rank : item.rank, i,
                        std::unique_ptr<Word[]>(new Word[2]{tag,tag^90}),2});
    }
    std::sort(keys.begin(),keys.end(),[](const Projected& a, const Projected& b) {
        return a.rank < b.rank || (a.rank == b.rank && a.position < b.position);
    });
#if SETTLED
    bool ok = true;
    for (auto& key : keys) {
        ok &= key.ticket[0] != forbidden;
        key.ticket.reset();
    }
    if (!ok) return false;
#endif
    for (std::size_t i=0; i<child.size(); ++i) {
        std::size_t at = i;
        while (keys[at].position != i) {
            auto next = keys[at].position;
            std::swap(child[at],child[next]);
            keys[at].position=at;
            at=next;
        }
        keys[at].position=at;
    }
    return true;
}

extern "C" bool vive_projected_sort(Word n, Word cut, Word which, Word shape, Word reverse,
                                    Word forbidden, Word *result) {
    if (n == UINT64_MAX) return slice_clock_elapsed(cut,result);
    std::vector<Resident> cells;
    cells.reserve(n);
    for (Word i=0; i<n; ++i) {
        Word id=i+1;
        cells.push_back({rank_of(i,n,shape),id,std::unique_ptr<Word[]>(new Word[2]{id,id^90}),2});
    }
    rotation_meter(1);
    bool ok = cut <= n;
    if (ok) {
        auto child = which ? std::span(cells).subspan(cut) : std::span(cells).first(cut);
#if STABLE
        std::stable_sort(child.begin(),child.end(),[reverse](const Resident& a, const Resident& b) {
            return reverse ? a.rank>b.rank : a.rank<b.rank;
        });
#else
        ok = cached(child,reverse,forbidden);
#endif
    }
    rotation_meter(0);
    Word h=7+ok;
    for (auto i=cells.rbegin(); i!=cells.rend(); ++i) h=h*33+i->id;
    *result=h;
    return true;
}
