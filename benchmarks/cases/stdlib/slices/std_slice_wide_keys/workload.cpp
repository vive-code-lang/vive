#include "bench.hpp"
#include <vector>
namespace {
using Word = std::uint64_t;
struct Row { Word key, serial; bool operator==(const Row&) const = default; };
static_assert(sizeof(Row) == 16);
using Sort = bool (*)(const std::uint8_t *, std::size_t, std::uint8_t *, std::size_t,
                      Word, Word, Word, Word *);

Word key(Word i, std::string_view shape) {
    if (shape=="low-byte" || shape=="high-byte")
        return ((i*37+11)%23) << (shape=="high-byte" ? 56 : 0);
    if (shape=="three-bytes") return (i%3 << 56) | (i%7 << 24) | i%11;
    Word x=i%131;
    x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
    return x^(x>>31);
}
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    auto entry=reinterpret_cast<Sort>(symbol);
    constexpr Word n=257, cut=17;
    std::vector<Word> keys(n);
    std::vector<Row> original(n), output(n);
    for (Word i=0; i<n; ++i) {keys[i]=key(i,settings.shape); original[i]={keys[i],i};}
    auto expected=original;
    std::stable_sort(expected.begin()+cut,expected.end(),[](Row a,Row b){return a.key<b.key;});
    auto call = [&](Word fail) {
        Word status=UINT64_MAX;
        require(entry(reinterpret_cast<const std::uint8_t *>(keys.data()),keys.size()*8,
                      reinterpret_cast<std::uint8_t *>(output.data()),output.size()*16,n,cut,fail,&status),
                "wide-key export refused");
        return status;
    };
    require(call(cut+3)==0 && output==original,"projection refusal changed original rows");
    require(call(UINT64_MAX)==1 && output==expected,"wrong full-width stable order or untouched sibling");
    if (!settings.calls) return {0,0};
    auto run=[&] {
        require(call(UINT64_MAX)==1,"timed projection refused");
        Word h=7;
        for (auto row : output) h=(h*33+row.key)*33+row.serial;
        return h;
    };
    for (Word i=0; i<std::min<Word>(settings.calls,64); ++i) run();
    auto clock=[&](Word reset) {
        Word ticks=0;
        require(entry(nullptr,0,nullptr,0,UINT64_MAX,reset,0,&ticks),"wide-key clock failed");
        return ticks;
    };
    clock(1);
    Word checksum=0;
    for (Word i=0; i<settings.calls; ++i) checksum+=run();
    return {clock(0),checksum};
}
