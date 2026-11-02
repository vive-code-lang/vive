#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_mov_channel(const Byte *prefs,std::size_t pn,const Byte *reg,std::size_t rn,const Byte *ids,std::size_t in,Word ch,Word order,Word mask,Word be,Word *tag,Word *bitmap,Word *mode){
    if(!admit(read(prefs,pn),read(reg,rn),read(ids,in),out(tag),out(bitmap),out(mode)))return false;
    auto word=[&](const Byte *p,std::size_t n,Word at,Word &v){if(at>n || n-at<4)return false;v=0;
        for(unsigned i=0;i<4;++i)v|=Word(p[at+i])<<(8*(be?3-i:i));return true;};
    for(Word pi=0;pi<pn;pi+=4){Word candidate;if(!word(prefs,pn,pi,candidate))return false;if(!candidate)break;
        if((candidate&65535)!=ch)continue;
        for(Word at=0;;){Word key;if(!word(reg,rn,at,key))return false;const Word count=key&65535;
            if(!count){
                if(!ch){*tag=candidate;*bitmap=0;*mode=0;return true;}
                break;
            }
            at+=4;
            if(key==candidate){bool same=true;
                for(Word i=0;i<ch && same;++i){Word a,b;if(!word(reg,rn,at+4*i,a)||!word(ids,in,4*i,b))return false;same=a==b;}
                if(same){*tag=candidate;*bitmap=0;*mode=0;return true;}break;
            }at+=4*count;
        }
    }
    const bool native=order==1 && mask<0x40000;*tag=native?0x10000:0;*bitmap=native?mask:0;*mode=native?0:order==0?2:1;return true;
}
