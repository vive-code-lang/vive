// SPDX-License-Identifier: LGPL-2.1-or-later
#include <cstdint>
#include <cstring>
#include <string>
using W=std::uint64_t;
extern "C" bool render(const std::uint8_t *names,W bytes,const std::uint8_t *special,W specials,W stride,
                       W detail,W raw,std::uint8_t *dst,W cap,W *length) {
    if(stride<4 || detail>=stride) return false;
    auto id=static_cast<std::uint32_t>(raw);W at=W(id)*stride;bool numeric=false;
    const std::uint8_t *rows=names;W total=bytes;
    if(at>=bytes || !names[at]) {
        W row;
        if(id==UINT32_MAX) row=0;
        else if(id==768) row=1;
        else if(id==512) row=2;
        else {numeric=true;row=id>=1024&&id<2048?4:3;if(row==4)id-=1024;}
        at=row*stride;rows=special;total=specials;
    }
    at+=detail;W written=0;
    while(at<total && rows[at]) {if(written==cap)return false;dst[written++]=rows[at++];}
    if(at==total) return false;
    if(numeric) {
        auto number=std::to_string(static_cast<std::int32_t>(id));
        for(char c:number){if(written==cap)return false;dst[written++]=c;}
    }
    *length=written;return true;
}
