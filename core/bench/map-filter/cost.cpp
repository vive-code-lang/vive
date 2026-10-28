#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <unordered_map>
#include <utility>

struct Owner {
    std::unique_ptr<std::uint64_t[]> data;
    std::size_t size;
    explicit Owner(std::uint64_t tag) : data(new std::uint64_t[2]{tag, tag ^ 90}), size(2) {}
};
static_assert(sizeof(Owner) == 16 && alignof(Owner) == 8);
static_assert(sizeof(std::uint64_t) == 8 && alignof(std::uint64_t) == 8);
static std::uint64_t tag(std::uint64_t value) { return value; }
static std::uint64_t tag(const Owner& value) { return value.data[0]; }
static void edit(std::uint64_t& value) { value += 17; }
static void edit(Owner& value) { value.data[0] += 17; value.data[1] = value.data[0] ^ 90; }
static std::uint64_t mix(std::uint64_t h) {
    h = (h ^ (h >> 30)) * UINT64_C(13787848793156543929);
    h = (h ^ (h >> 27)) * UINT64_C(10723151780598845931);
    return h ^ (h >> 31);
}
static std::uint64_t fold(std::uint64_t h, std::uint64_t word) { return (h ^ word) * UINT64_C(1099511628211); }
struct Hash {
    std::size_t operator()(std::uint64_t value) const noexcept {
        return mix(fold(UINT64_C(14695981039346656037), value));
    }
    std::size_t operator()(const Owner& value) const noexcept {
        auto h = fold(UINT64_C(14695981039346656037), value.size);
        for (std::size_t i=0; i<value.size; ++i) h = fold(h, value.data[i]);
        return mix(h);
    }
};
struct Equal {
    bool operator()(std::uint64_t a, std::uint64_t b) const noexcept { return a==b; }
    bool operator()(const Owner& a, const Owner& b) const noexcept {
        return a.size==b.size && std::equal(a.data.get(), a.data.get()+a.size, b.data.get());
    }
};
#ifdef OWNED
using Item = Owner;
#else
using Item = std::uint64_t;
#endif
using Map = std::unordered_map<Item,Item,Hash,Equal>;

// Use ordinary mutable iterators for value edits. A partial extraction takes
// the resident node and leaves all unvisited entries in the original table.
extern "C" __attribute__((noinline)) void xatu_map_filter_region(Map& table,std::uint64_t mode,std::uint64_t n,
    std::uint64_t& visited,std::uint64_t& erased,std::uint64_t& sum) {
    const auto limit = mode==3 ? 1 : mode==5 ? 0 : n+1;
    for (auto it=table.begin(); it!=table.end() && erased<limit;) {
        auto current=it++;
        const auto id=tag(current->first)>>6;
        ++visited;
        if (mode==4) edit(current->second);
        if (mode==0 || ((mode==1 || mode==4) && (id&1))) continue;
        if (mode==3) {
            auto node=table.extract(current);
            sum+=id+tag(node.mapped());
        } else {
            sum+=id+tag(current->second);
            table.erase(current);
        }
        ++erased;
    }
}
extern "C" bool vive_map_cost(std::uint64_t n,std::uint64_t mode,std::uint64_t sparse,std::uint64_t* result) {
    Map table;
    table.reserve(sparse ? n*4 : n);
    for (std::uint64_t i=0; i<n; ++i) table.emplace(Item((i<<6)|11),Item(i^256));
    std::uint64_t visited=0, erased=0, sum=0;
    xatu_map_filter_region(table,mode,n,visited,erased,sum);
    for (const auto& [key,value] : table) sum+=(tag(key)>>6)+tag(value);
    *result=(((7*33+visited)*33+erased)*33+sum)*33+table.size();
    return true;
}
