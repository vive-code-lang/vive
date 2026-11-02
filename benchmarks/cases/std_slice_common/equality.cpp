#define state_query directional_query
#include "historical.cpp"
#undef state_query
#include <ranges>
extern "C" bool slice_clock_elapsed(Word, Word *);
extern "C" bool rotation_meter(Word);
#if OWNER
static bool operator==(const Item& a, const Item& b) { return compare(a,b) == 0; }
#endif
extern "C" bool vive_equality(Word n, Word mode, Word *result) {
    if (n == UINT64_MAX) return slice_clock_elapsed(mode,result);
    std::vector<Item> data;
    data.reserve(n);
    for (Word i=0; i<n; ++i) data.push_back(make_item((mode==3 ? i%4 : i)*33+7));
    rotation_meter(1);
    Word h=7;
    if (data.empty()) h*=33;
    else {
        auto delimiter=std::span<const Item>(data).first(1);
        for (auto part : std::views::split(std::span<const Item>(data),delimiter))
            h=h*33+std::ranges::distance(part);
    }
    *result=h*33+n;
    rotation_meter(0);
    return true;
}
