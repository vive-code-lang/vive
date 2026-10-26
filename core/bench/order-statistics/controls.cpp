#include <algorithm>
#include <cstdint>
#include <memory>
#include <vector>

namespace {
using Word = std::uint64_t;
Word rank(Word n,Word mode,Word i) {
    Word x=i*11400714819323198485ull;
    x ^= x >> 27;
    if (mode==0) return x;
    if (mode==1) return (x >> 48) & 31;
    return mode==2 ? i : n-i-1;
}
struct Payload {
    std::unique_ptr<Word[]> data;
    std::size_t len;
    explicit Payload(Word k) : data(new Word[2]{k,k^90}), len(2) {}
    bool operator<(const Payload& b) const {
        return std::lexicographical_compare(data.get(),data.get()+len,b.data.get(),b.data.get()+b.len);
    }
};
Word score(Word x) { return x; }
Word score(const Payload& p) { return p.data[0]*257+p.data[1]; }

struct Digest {
    Word sorted=0,lo=0,lx=0,pivot=0,hi=0,hx=0;
    void observe(bool select,std::size_t i,std::size_t nth,Word x) {
        if (!select) sorted=sorted*33+x;
        else if (i<nth) { lo+=x; lx^=x; }
        else if (i==nth) pivot=x;
        else { hi+=x; hx^=x; }
    }
    Word finish() const { return ((((sorted*33+lo)*33+lx)*33+pivot)*33+hi)*33+hx; }
};

template<class T>
Word work(Word n,Word mode,bool select) {
    std::vector<T> v;
    v.reserve(n);
    for (Word i=0;i<n;++i) v.emplace_back(rank(n,mode,i));
    const auto nth = v.size()/2;
    if (select) {
        if (!v.empty()) std::nth_element(v.begin(),v.begin()+nth,v.end());
    } else {
        std::sort(v.begin(),v.end());
    }
    Digest d;
    while (!v.empty()) {
        d.observe(select,v.size()-1,nth,score(v.back()));
        v.pop_back();
    }
    return d.finish();
}
}

extern "C" bool run_sort_words(Word n,Word m,Word *out) { *out=work<Word>(n,m,false); return true; }
extern "C" bool run_select_words(Word n,Word m,Word *out) { *out=work<Word>(n,m,true); return true; }
extern "C" bool run_sort_owners(Word n,Word m,Word *out) { *out=work<Payload>(n,m,false); return true; }
extern "C" bool run_select_owners(Word n,Word m,Word *out) { *out=work<Payload>(n,m,true); return true; }
