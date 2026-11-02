#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <span>
using Word=std::uint64_t;using Byte=std::uint8_t;
using View=std::span<const Byte>;
extern "C" Word hand_join(const Byte*,std::size_t,const Byte*,std::size_t,Word*,Word*);
struct State { Word mark,pos,value; };
static bool fits(View data,Word pos,Word lim) {
    if (pos>=lim) return true;
    Word tail=pos<=data.size()?data.size()-pos:0;
    return 1+(lim-1-pos)/6<=tail/6;
}
static State walk(View data,Word pos,Word lim,Word init) {
    if (pos>=lim) return {0,pos,init};
    const View tail=pos<=data.size()?data.subspan(pos):View{};
    const Word required=1+(lim-1-pos)/6, fitted=tail.size()/6;
    const std::size_t span=std::min(required,fitted)*6;
    auto last=[&] {if(!span)return init;
        const auto *v=tail.data()+span-4;return Word(v[0])|(Word(v[1])<<8)|(Word(v[2])<<16)|(Word(v[3])<<24);};
    if(required<=fitted)return {0,pos+span,last()};
    if(tail.size()-span>=2)return {8,pos+span+2,(Word(tail[span])<<8)|tail[span+1]};
    return {4,pos+span,last()};
}
template<int K> static bool parent(const Byte *a,std::size_t an,const Byte *b,std::size_t bn,const Byte *c,std::size_t cn,
    Word start,Word lim,Word seed,Word mode,Word *code,Word *pos,Word *value,Word *lhs,Word *rhs){
    View data(a,an),left(b,bn);Word x=seed,y=seed^123;State row{0,start,seed};
    if constexpr(K==3) if(!mode){*code=fits(data,start,lim);*pos=start;*value=seed;*lhs=seed;*rhs=seed;return true;}
    if constexpr(K==0 || K==2){row=walk(data,start,lim,seed);if constexpr(K==2)x^=row.value;}
    Word status=mode?hand_join(b,bn,c,cn,&x,&y):16;
    if constexpr(K==1)row=walk(data,start,lim,x);
    if constexpr(K==2)row=walk(left,start,lim,y);
    *code=status*16+row.mark;*pos=row.pos;*value=row.value;*lhs=x;*rhs=y;return true;
}
#define ROOT(name,k) extern "C" bool hand_##name(const Byte *a,std::size_t an,const Byte *b,std::size_t bn,const Byte *c,std::size_t cn,Word start,Word lim,Word seed,Word mode,Word *o,Word *p,Word *v,Word *x,Word *y){return parent<k>(a,an,b,bn,c,cn,start,lim,seed,mode,o,p,v,x,y);}
ROOT(before_join,0) ROOT(after_join,1) ROOT(two_loops,2) ROOT(branch_join,3)
