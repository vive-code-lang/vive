#include "ranges.hpp"
#include <algorithm>
#include <cstring>
using namespace video;
static unsigned be(const byte *p,int n){unsigned v=0;for(int i=0;i<n;++i)v=v*256+p[i];return v;}
extern "C" bool cpp_video_qtrle(const byte*s,size_t n,byte*d,size_t cap,word w,word h,word pitch,word flip,word*out){
    if(!admitted(read(s,n),write(d,cap),result(out))||!w||!h||w>INT32_MAX||h>INT32_MAX||n<4)return false;
    size_t end=be(s,4)&0x3fffffff;if(end<4||end>n)return false;
    if(end<8){*out=0;return true;}
    bool partial=be(s+4,2)&8;if(partial&&end<14)return false;
    size_t first=partial?be(s+6,2):0,rows=partial?be(s+10,2):h;
    if(first+rows>h)return false;
    auto walk=[&](bool paint,word&changed){size_t p=partial?14:6;changed=0;
        for(size_t r=first;r<first+rows;++r){if(p==end)return false;unsigned skip=s[p++];
            if(!skip)return p==end;
            size_t col=skip-1;if(col>w)return false;
            while(true){if(p==end)return false;unsigned op=s[p++];
                if(op==255)break;
                if(!op){if(p==end||!s[p])return false;col+=s[p++]-1;if(col>w)return false;continue;}
                size_t run=op<128?op:256-op,bytes=op<128?3*run:3;
                if(run>w-col||bytes>end-p)return false;
                if(paint){auto dest=d+(flip?h-1-r:r)*pitch+3*col;if(op<128)std::memcpy(dest,s+p,bytes);
                    else for(size_t k=0;k<run;++k)std::memcpy(dest+3*k,s+p,3);}
                p+=bytes;col+=run;changed+=run;
            }
        }return true;
    };
    word changed;if(!walk(false,changed))return false;
    if(changed){if(flip>1||pitch>0x80000000||w*3>pitch||cap<(h-1)*pitch+w*3)return false;walk(true,changed);}
    *out=changed==0?0:changed==w*h?2:1;return true;
}
