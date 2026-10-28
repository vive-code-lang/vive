#include <cstdint>
#include <deque>
#include <memory>
#include <utility>

#ifdef OWNED
struct Item { std::unique_ptr<std::uint64_t[]> data; std::size_t len; };
static_assert(sizeof(Item)==16 && alignof(Item)==8);
static Item make(std::uint64_t value) {
    return {std::unique_ptr<std::uint64_t[]>(new std::uint64_t[2]{value,value^90}),2};
}
static std::uint64_t tag(const Item& x) { return x.data[0]; }
#else
using Item=std::uint64_t;
static_assert(sizeof(Item)==8 && alignof(Item)==8);
static Item make(std::uint64_t value) { return value; }
static std::uint64_t tag(Item x) { return x; }
#endif

#ifdef MARKERS
extern "C" __attribute__((noinline))
#else
static __attribute__((always_inline)) inline
#endif
bool xatu_deque_swap_region(std::deque<Item>& q,std::uint64_t left,std::uint64_t right) {
    if (left>=q.size() || right>=q.size()) return false;
    if (left!=right) std::swap(q[left],q[right]);
    return true;
}

extern "C" __attribute__((noinline))
bool clang_deque_swap_work(std::uint64_t n,std::uint64_t front,std::uint64_t shape,std::uint64_t,
                           std::uint64_t* result) {
    std::deque<Item> q;
    for (std::uint64_t i=0;i<n;++i) {
        if (i<front) q.push_front(make(i));
        else q.push_back(make(i));
    }
    std::uint64_t left=0,right=n-1;
    if (shape==1) left=right=n/2;
    if (shape==2) {right=n/2; left=right-1;}
    if (shape==3) left=n;
    std::uint64_t h=xatu_deque_swap_region(q,left,right)?11:13;
    while (!q.empty()) {
        h=h*33+tag(q.front());
        q.pop_front();
    }
    *result=h;
    return true;
}
