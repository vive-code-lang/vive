// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
using namespace video;
extern "C" bool cpp_video_jls_parameters(byte *dst,size_t nd,word depth,word near,word all,word maximum,word first,word second,word third,word period,word *count){
    if(!admitted(write(dst,nd),result(count))||nd<44||depth<2||depth>16||near>255||all>1||maximum>65535||
       first>65535||second>65535||third>65535||period>65535)return false;
    word m=all||!maximum?(word(1)<<depth)-1:maximum;
    word factor=m>=128?(std::min<word>(m,4095)+128)/256:256/(m+1);
    auto threshold=[&](word given,word basic,word base,word slope,word lower){
        if(given&&!all)return given;
        word v=m>=128?(basic-base)*factor+base+slope*near:std::max(base,basic/factor+slope*near);
        return v>=lower&&v<=m?v:lower;
    };
    word a=threshold(first,3,2,3,near+1),b=threshold(second,7,3,5,a),c=threshold(third,21,4,7,b);
    word step=2*near+1,q=(m+step-1)/step;
    word qbpp=q?64-__builtin_clzll(q):0,bpp=std::max<word>(2,64-__builtin_clzll(m));
    word values[]={m,a,b,c,all||!period?64:period,step,q+1,qbpp,bpp,2*(bpp+std::max<word>(8,bpp))-qbpp,std::max<word>(2,(q+33)/64)};
    for(int i=0;i<11;++i)for(int j=0;j<4;++j)dst[4*i+j]=values[i]>>(8*j);*count=44;return true;
}
