#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_caf_index(const Byte *src,std::size_t len,Byte *dst,std::size_t cap,
    Word count,Word stride,Word be,Word bytes,Word frames,Word priming,Word tail,Word *entries,Word *total,Word *duration) {
    if(!admit(read(src,len),write(dst,cap),out(entries),out(total),out(duration))) return false;
    Word cursor=0, used=0, pos=0, ts=0-priming, prior=0;
    auto length=[&](Word fixed,Word &v) {
        v=fixed;
        if (!fixed) for(unsigned i=0;i<4;++i) {
            if(cursor>=len) return false;
            const auto b=src[cursor++]; v=(v<<7)+(b&127); if(!(b&128)) break;
        }
        return true;
    };
    auto put=[&](Word offset,Word v) {
        if(offset>cap || cap-offset<8) return false;
        for(unsigned i=0;i<8;++i) dst[offset+i]=v>>(8*(be ? 7-i : i));
        return true;
    };
    for(Word i=0;i<count;++i) {
        if(used && prior==ts) --used;
        const Word offset=used++*stride;
        if(!put(offset,pos) || !put(offset+8,ts)) return false;
        prior=ts; Word n,step;
        if(!length(bytes,n) || !length(frames,step)) return false;
        pos+=n; ts+=step;
    }
    ts-=tail; if(ts>INT64_MAX) return false;
    *entries=used; *total=pos; *duration=ts; return true;
}
