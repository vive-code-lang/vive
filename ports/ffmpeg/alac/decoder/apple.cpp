/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ALACDecoder.h"
#include "ALACBitUtilities.h"
#include <cstdio>
#include <vector>

static bool bytes(std::vector<uint8_t> &data,unsigned &n)
{
    uint8_t b[4];if(std::fread(b,1,4,stdin)!=4)return false;
    n=(unsigned)b[0]<<24|(unsigned)b[1]<<16|(unsigned)b[2]<<8|b[3];
    data.assign(n+64,0);return std::fread(data.data(),1,n,stdin)==n;
}
int main()
{
    ALACDecoder decoder;std::vector<uint8_t> data;unsigned n;
    if(!bytes(data,n) || decoder.Init(data.data(),n))return 1;
    unsigned frames=decoder.mConfig.frameLength,channels=decoder.mConfig.numChannels;
    unsigned width=(decoder.mConfig.bitDepth+7)/8;
    std::vector<uint8_t> pcm((size_t)frames*channels*width+64);
    while(bytes(data,n)){
        BitBuffer bits;BitBufferInit(&bits,data.data(),n);uint32_t actual=0;
        int rc=decoder.Decode(&bits,pcm.data(),frames,channels,&actual);
        if(rc){std::fprintf(stderr,"Apple Decode returned %d\n",rc);return 1;}
        std::fwrite(pcm.data(),width*channels,actual,stdout);
    }
    return 0;
}
