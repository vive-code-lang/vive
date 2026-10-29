#include "items.hpp"

static void edit(std::uint64_t& value) { value += 17; }
static void edit(Owner& value) { value.data[0] += 17; value.data[1] = value.data[0] ^ 90; }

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
