#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_amr_parser(const Byte *p,std::size_t n,Word wide,Word channels,Word complete,Word missing,Word rate,Byte *state,std::size_t cap){
    static constexpr unsigned widths[]={13,14,16,18,20,21,27,32,6,1,1,1,1,1,1,1,18,24,33,37,41,47,51,59,61,6,1,1,1,1,1,1};
    if(!admit(read(p,n),write(state,cap)) || cap<56)return false;
    auto get=[&](unsigned at){Word v=0;for(unsigned j=0;j<8;++j)v|=Word(state[8*at+j])<<(8*j);return v;};
    auto put=[&](unsigned at,Word v){for(unsigned j=0;j<8;++j)state[8*at+j]=v>>(8*j);};
    Word cursor=get(3),carry=get(4),next=n;
    if(!complete){Word at=0;bool partial=false;
        while(cursor<channels){Word width=carry?carry-1:0;if(!carry){const Word mode=(wide<<4)+(((at<n?p[at]:0)>>3)&15);
            if(mode>=32)return false;width=widths[mode];}
            at+=width;if(at>=n){carry=at-n+1;partial=true;break;}carry=0;++cursor;
        }
        if(partial)next=missing;else{next=carry?missing:at;cursor=channels?cursor%channels:0;}
        if(next!=missing){Word sum=get(5),count=get(6)+1;if(sum<UINT64_MAX-next && count){sum+=next;rate=sum/count*400;put(5,sum);put(6,count);}}
    }
    put(0,next);put(1,wide?320:160);put(2,rate);put(3,cursor);put(4,carry);return true;
}
