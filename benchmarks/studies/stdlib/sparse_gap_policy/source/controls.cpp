#include <algorithm>
#include <array>
#include <cstdint>
#include <memory>
#include <optional>
#include <vector>

using Word=std::uint64_t;
template <typename Slot, typename Make, typename Fold>
static bool gap(Word cap,Word stride,Word cut,Word extra,Word* result,Make make,Fold fold) {
    std::vector<Slot> cells(cap);
    for (Word i=0;i<cap;i++)
        if (stride && !(i & (stride-1))) cells[i]=make(i);
    if (cut>cap) return false;
    if (extra) {
        cells.resize(cap+extra);
        std::move_backward(cells.begin()+cut,cells.begin()+cap,cells.end());
        for (Word i=cut;i<cut+extra;i++) cells[i].reset();
    }
    Word h=17;
    for (auto& item:cells) {
        h*=33;
        if (item) {h=fold(h,*item);item.reset();}
    }
    *result=h;
    return true;
}
extern "C" bool cpp_words(Word n,Word stride,Word cut,Word extra,Word* out) {
    return gap<std::optional<Word>>(n,stride,cut,extra,out,[](Word i){return i+11;},
        [](Word h,Word tag){return h+tag;});
}
extern "C" bool cpp_owners(Word n,Word stride,Word cut,Word extra,Word* out) {
    using Payload=std::array<Word,2>;
    return gap<std::unique_ptr<Payload>>(n,stride,cut,extra,out,
        [](Word i){return std::make_unique<Payload>(Payload{i+11,i^90});},
        [](Word h,const Payload& p){return (h+p[0])*33+p[1];});
}
