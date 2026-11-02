#include "views.hpp"
#include "raw_host.h"
using namespace format;
extern "C" bool cpp_format_rawvideo(Word h,const Byte *plan,std::size_t len,Word planes,Word packet,Word physical,Word padded,Word eof,Word *pts,Word *status,Word *corrupt){
    if(!admit(read(plan,len),out(pts),out(status),out(corrupt)))return false;
    Word pos=0,why=0,stamp=0,damaged=0,off=0;
    const bool opened=padded ? vrv_new_packet(h,packet,&pos,&why) : vrv_get_packet(h,packet,&pos,&why);
    if(opened){
        const Word divisor=padded ? physical : packet;if(!divisor)return false;
        stamp=!padded && pos>INT64_MAX ? Word(0)-((Word(0)-pos)/divisor) : pos/divisor;
        if(padded){
            auto word=[&](Word at){return Word(plan[at])|(Word(plan[at+1])<<8)|(Word(plan[at+2])<<16)|(Word(plan[at+3])<<24);};
            for(Word i=0;i<planes;++i){const Word at=i*12;if(at>len || len-at<12)return false;
                const Word width=word(at),stride=word(at+4),rows=word(at+8);if(stride<width)return false;
                for(Word j=0;j<rows;++j){if(off>packet || width>packet-off)return false;Word got=0;
                    if(!vrv_read_row(h,off,width,&got,&why)){if(why!=eof || !off)goto done;got=0;}
                    if(got!=width){if(!vrv_zero(h,off,packet-off))return false;damaged=1;why=0;goto done;}
                    if(!vrv_skip(h,stride-width))return false;off+=width;
                }
            }
            if(off>packet || (off<packet && !vrv_zero(h,off,packet-off)))return false;
        }
    }
done: *pts=stamp;*status=why;*corrupt=damaged;return true;
}
