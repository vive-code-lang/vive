#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_caf_chunks(const Byte *p,std::size_t n,Word body,Word found,Word seekable,Word *tag,Word *size,Word *target,Word *audio){
    if(!admit(read(p,n),out(tag),out(size),out(target),out(audio)) || n<12)return false;
    Word code=0,length=0,payload=0,next=UINT64_MAX;
    for(int i=0;i<4;++i)code=(code<<8)|p[i];
    for(int i=4;i<12;++i)length=(length<<8)|p[i];
    if(code==0x64617461){
        if(body>Word(INT64_MAX)-4)return false;
        if(length>INT64_MAX)payload=UINT64_MAX;
        else {if(length<4 || length-4>Word(INT64_MAX)-body-4)return false;payload=length-4;}
    } else if(length>INT64_MAX && code!=0x6368616e && code!=0x6b756b69 && code!=0x70616b74 && code!=0x696e666f){
        if(!found)return false;code=UINT64_MAX;
    }
    if(seekable && length && length<=INT64_MAX){if(body>Word(INT64_MAX)-length)return false;next=body+length;}
    *tag=code;*size=length;*target=next;*audio=payload;return true;
}
