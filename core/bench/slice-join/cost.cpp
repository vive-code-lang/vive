#include <cstdint>
#include <vector>
extern "C" void join_start(), join_stop();
using Word=std::uint64_t;
using Row=std::vector<Word>;

extern "C" __attribute__((noinline)) void join_work(const std::vector<Row>& rows,const Row& sep,Row& dest) {
    Word size=rows.empty()?0:(rows.size()-1)*sep.size();
    for(const auto& row:rows) size+=row.size();
    dest.reserve(size);
    for(std::size_t i=0;i<rows.size();++i) {
        if(i) dest.insert(dest.end(),sep.begin(),sep.end());
        dest.insert(dest.end(),rows[i].begin(),rows[i].end());
    }
}
extern "C" bool vive_measure_join(Word n,Word width,Word gap,Word *digest) {
    std::vector<Row> rows;
    rows.reserve(n);
    for(Word i=0;i<n;++i) {
        auto& row=rows.emplace_back();
        row.reserve(width);
        for(Word j=0;j<width;++j) row.push_back(i*width+j+1);
    }
    Row sep;
    sep.reserve(gap);
    for(Word i=0;i<gap;++i) sep.push_back(n*width+i+1);
    Row dest;
    join_start();
    join_work(rows,sep,dest);
    join_stop();
    Word h=dest.size();
    while(!dest.empty()) { h=h*33 ^ dest.back(); dest.pop_back(); }
    *digest=h;
    return true;
}
