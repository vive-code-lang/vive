// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <array>
#include <cstddef>
#include <cstdint>
using B=std::uint8_t;using W=std::uint64_t;
namespace {
template<typename T, T Polynomial> constexpr std::array<T,256> crc_table(){
    std::array<T,256> table{};
    for(unsigned i=0;i<256;++i){
        T x=T(i<<(8*sizeof(T)-8));
        for(unsigned b=0;b<8;++b)x=T((x<<(1))^((x>>(8*sizeof(T)-1))?Polynomial:0));
        table[i]=x;
    }
    return table;
}
constexpr auto crc8=crc_table<std::uint8_t,7>();
constexpr auto crc16=crc_table<std::uint16_t,0x8005>();
struct Reader{
    const B *p;W window=0;unsigned available=0;
    int take(unsigned bits){
        while(available<bits){window=(window<<8)|*p++;available+=8;}
        available-=bits;
        unsigned mask=(1u<<bits)-1,sign=1u<<(bits-1);
        return int(((unsigned(window>>available)&mask)^sign)-sign);
    }
};
}
extern "C" bool cpp_audio_flac_stereo(const B *src,size_t n,B *dst,size_t cap,W *pcm,W *consumed){
    if(n<7||src[0]!=255||src[1]!=248||src[2]!=137||src[4]!=0||src[6]!=2)return false;
    unsigned bits=src[3]==0x1c?24:16;
    bool side=src[3]==0xa8;
    if(!side&&src[3]!=0x18&&src[3]!=0x1c)return false;
    size_t other=7+32*bits,end=other+1+32*(bits+side)+2,width=bits==16?2:4;
    if(n<end||cap<512*width||src[other]!=2)return false;
    B header=0;for(unsigned i=0;i<6;++i)header=crc8[header^src[i]];
    std::uint16_t checksum=0;for(size_t i=0;i<end;++i)checksum=(checksum<<8)^crc16[(checksum>>8)^src[i]];
    if(header||checksum)return false;
    Reader left{src+7},right{src+other+1};
    for(unsigned i=0;i<256;++i){
        int a=left.take(bits),b=right.take(bits+side);
        if(side){int mid=2*a+(b&1);a=(mid+b)>>1;b=(mid-b)>>1;}
        for(int x:{a,b}){
            auto aligned=std::uint32_t(x)<<(8*width-bits);
            for(unsigned k=0;k<width;++k)*dst++=B(aligned>>(8*k));
        }
    }
    *pcm=512*width;*consumed=end;return true;
}
