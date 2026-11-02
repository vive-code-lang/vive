// SPDX-License-Identifier: LGPL-2.1-or-later
#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <string>
using W=std::uint64_t;
extern "C" bool parse(const std::uint8_t *input,W length,const std::uint8_t *table,W bytes,W stride,W limit,W *id,W *range) {
    if(stride<4) return false;
    std::string text(reinterpret_cast<const char *>(input),length);
    W found=UINT32_MAX,overflow=0;
    bool ambi=text.rfind("AMBI",0)==0,user=text.rfind("USR",0)==0;
    if(ambi || user) {
        char *end=nullptr;errno=0;
        long value=std::strtol(text.c_str()+(ambi?4:3),&end,0);
        overflow=errno==ERANGE;
        const long upper=static_cast<long>(limit), lower=-upper-1;
        if(value>upper){value=upper;overflow=1;}
        if(value<lower){value=lower;overflow=1;}
        auto word=static_cast<std::uint32_t>(value);
        if(ambi && word<1024) found=word+1024;
        if(user && end==text.c_str()+length && word<0x80000000U) found=word;
    } else if(text=="UNK") found=768;
    else if(text=="UNSD") found=512;
    else if(!text.empty() && text.size()<=4) {
        for(W at=0;at<bytes;at+=stride) {
            if(bytes-at<4) return false;
            std::uint32_t key=0,stored;
            std::memcpy(&key,text.data(),text.size());std::memcpy(&stored,table+at,4);
            if(key==stored) {found=at/stride;break;}
        }
    }
    *id=found;*range=overflow;return true;
}
