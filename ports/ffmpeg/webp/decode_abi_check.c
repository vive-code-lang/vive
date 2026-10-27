/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "webp.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc,char **argv)
{
    unsigned char src[16384],dst[16384],saved[sizeof dst];
    size_t n=fread(src,1,sizeof src,stdin);
    if(!n || !feof(stdin) || ferror(stdin) || argc!=2) return 2;
    memset(saved,0x71,sizeof saved);
    memcpy(dst,saved,sizeof dst);
    uint64_t written=9287;
    size_t capacity=sizeof dst;
    if(!strcmp(argv[1],"short")) {
        uint64_t w,h,a,off,size;
        if(!vive_webp_info(src,n,&w,&h,&a,&off,&size)) return 2;
        capacity=(size_t)(w*h*4-1);
    }
    if(!strcmp(argv[1],"alias")) {
        unsigned char source_saved[sizeof src];
        memcpy(source_saved,src,n);
        if(webp_decode_argb(src,n,src,n,&written) || written!=9287) return 1;
        if(memcmp(src,source_saved,n)) return 1;
        if(webp_decode_rgba(src,n,dst,capacity,(uint64_t *)dst)) return 1;
    } else if(webp_decode_argb(src,n,dst,capacity,&written) || written!=9287 ||
              webp_decode_rgba(src,n,dst,capacity,&written) || written!=9287) return 1;
    return memcmp(dst,saved,sizeof dst)!=0;
}
