/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "webp.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void check(bool test) { if(!test) abort(); }

int main(void)
{
    uint8_t out[320], saved[320];
    uint8_t pixels[]={255,1,9,0, 1,2,3,4, 5,6,7,8}, index[]={0,1,2};
    uint64_t len=71, bound=72,colors=73,alpha=74;
    memset(out,0xa5,sizeof out);memcpy(saved,out,sizeof out);
    check(!vive_webp_plan(index,sizeof index,pixels,8,3,1,&bound,&colors,&alpha));
    check(bound==72 && colors==73 && alpha==74);
    check(!vive_webp_encode(index,sizeof index,pixels,8,out,sizeof out,3,1,&len));
    check(!vive_webp_encode(pixels,sizeof pixels,NULL,0,out,20,3,1,&len));
    uint8_t alias[sizeof out], alias_saved[sizeof out];
    memset(alias,0xa5,sizeof alias);memcpy(alias,pixels,sizeof pixels);memcpy(alias_saved,alias,sizeof alias);
    check(vive_webp_plan(alias,sizeof pixels,NULL,0,3,1,&bound,&colors,&alpha));
    check(bound<=sizeof alias);
    check(!vive_webp_encode(alias,sizeof pixels,NULL,0,alias,sizeof alias,3,1,&len));
    check(!memcmp(alias,alias_saved,sizeof alias));
    check(len==71 && !memcmp(out,saved,sizeof out));
    check(vive_webp_encode(pixels,sizeof pixels,NULL,0,out+1,sizeof out-2,3,1,&len));
    check(out[0]==0xa5 && !memcmp(out+1+len,saved+1+len,sizeof out-1-len));
    uint64_t w=0,h=0,offset=0,count=0;
    check(vive_webp_info(out+1,len,&w,&h,&alpha,&offset,&count));
    check(w==3 && h==1 && alpha==1 && offset==20 && count>=6);
    out[2]^=1;
    check(!vive_webp_info(out+1,len,&w,&h,&alpha,&offset,&count));
    check(w==3 && h==1 && alpha==1 && offset==20);
    puts("encoder and structural scalar/buffer sentinels passed");
    return 0;
}
