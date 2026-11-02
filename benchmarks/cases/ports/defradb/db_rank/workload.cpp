// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <vector>

namespace {
using Byte = std::uint8_t;
using Word = std::uint64_t;
using Bytes = std::vector<Byte>;
using Rank = bool (*)(const Byte *, std::size_t, const Byte *, std::size_t, Word *, Word *);
struct Batch { Bytes indexes, filters; Word selected, wide = 0; };
void word(Bytes &bytes, Word n) {
    for (unsigned i = 0; i < 8; ++i) { bytes.push_back(static_cast<Byte>(n)); n >>= 8; }
}
void index(Bytes &bytes, Byte flags, Word estimate, std::initializer_list<Word> fields) {
    bytes.push_back(flags); word(bytes,estimate); word(bytes,8*fields.size());
    for (auto field : fields) word(bytes,field);
}
void condition(Bytes &bytes, Word id, Byte op, Byte wrapper = 0) {
    word(bytes,id); bytes.push_back(op); bytes.push_back(wrapper);
}
Batch four(unsigned variant) {
    Batch b{{},{},variant == 0 ? Word(3) : Word(4)};
    condition(b.filters,1,1,20); condition(b.filters,2,7); condition(b.filters,2,3);
    index(b.indexes,2,0,{1}); index(b.indexes,0,0,{}); index(b.indexes,4,0,{2});
    index(b.indexes,variant == 1 ? 0 : 4,variant == 0 ? UINT64_MAX : 0,{1,2});
    return b;
}
Batch hundred() {
    Batch b{{},{},100};
    condition(b.filters,1,3); condition(b.filters,1,5); condition(b.filters,3,1);
    for (unsigned i = 0; i < 100; ++i) index(b.indexes,4,100-i,{1,3,0});
    return b;
}
void check(Rank rank, Batch b) {
    const auto indexes = b.indexes, filters = b.filters;
    Word selected = UINT64_MAX, wide = UINT64_MAX;
    bench::require(rank(b.indexes.data(),b.indexes.size(),b.filters.data(),b.filters.size(),&selected,&wide) &&
                   selected == b.selected && wide == b.wide && b.indexes == indexes && b.filters == filters,
                   "incorrect ranked index, wide-prefix result or borrowed input write");
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto rank = reinterpret_cast<Rank>(symbol);
    const bool many = settings.shape == "hundred-indexes";
    require(many || settings.shape == "four-indexes","unknown index-selector shape");
    std::vector<Batch> batches = many ? std::vector<Batch>{hundred()} : std::vector<Batch>{four(0),four(1),four(2)};
    for (const auto &b : batches) check(rank,b);
    check(rank,Batch{{},{},0});
    Batch tied{{},{},1}; condition(tied.filters,1,1,19);
    index(tied.indexes,5,0,{1}); index(tied.indexes,5,0,{1}); check(rank,tied);
    Batch wide_prefix{{},{},1,1};
    condition(wide_prefix.filters,1,1);
    index(wide_prefix.indexes,4,1,{1,1,1,1,1,1,1,1,1,1,1,1});
    check(rank,wide_prefix);
    Word s = 17, w = 23;
    const auto &b = batches.front();
    require(!rank(b.indexes.data(),16,b.filters.data(),b.filters.size(),&s,&w) &&
            !rank(b.indexes.data(),b.indexes.size()-1,b.filters.data(),b.filters.size(),&s,&w) &&
            !rank(nullptr,b.indexes.size(),b.filters.data(),b.filters.size(),&s,&w) &&
            !rank(b.indexes.data(),b.indexes.size(),b.filters.data(),b.filters.size(),&s,&s) &&
            !rank(reinterpret_cast<Byte *>(&s),8,b.filters.data(),b.filters.size(),&s,&w) &&
            s == 17 && w == 23,"invalid index batch published a result");
    return measure(settings,[&](Word i) {
        const auto &batch = batches[i % batches.size()];
        Word selected = 0, wide = 0;
        const bool ok = rank(batch.indexes.data(),batch.indexes.size(),batch.filters.data(),batch.filters.size(),&selected,&wide);
        return selected + wide + ok;
    });
}
