/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/sha.h"
#include "libavutil/sha512.h"

int main(void)
{
    static const int bits[] = {160,224,256,224,256,384,512};
    static const int chunks[] = {1,7,64,127,513,1048576};
    static const int extras[] = {511,512,513,4095,8192,65537,1048576};
    uint8_t *input = av_malloc(1048576 + 1);
    struct AVSHA *ctx = av_sha_alloc();
    struct AVSHA512 *ctx5 = av_sha512_alloc();
    if (!ctx || !ctx5 || !input)
        return 1;
    for (int n=0; n<1048576; n++)
        input[n+1] = (n*31+5) ^ (n>>7);
    if (av_sha_init(ctx, 384) >= 0 || av_sha512_init(ctx5,160) >= 0)
        return 2;
    for (int h=0; h<7; h++) {
        int size = bits[h]/8;
        for (int j=0; j<267; j++) {
            int n = j < 260 ? j : extras[j-260];
            for (int k=0;k<6;k++) {
                uint8_t out[66];
                memset(out,0x5a,sizeof(out));
                if (h<3 ? av_sha_init(ctx,bits[h]) : av_sha512_init(ctx5,bits[h]))
                    return 3;
                for (int at=0; at<n; at+=chunks[k]) {
                    int len = chunks[k] < n-at ? chunks[k] : n-at;
                    if (h<3)
                        av_sha_update(ctx,input+1+at,len);
                    else
                        av_sha512_update(ctx5,input+1+at,len);
                }
                if (h<3) av_sha_final(ctx,out+1);
                else av_sha512_final(ctx5,out+1);
                if (out[0] != 0x5a || out[size+1] != 0x5a)
                    return 4;
                printf("%d %d %d ",h,n,chunks[k]);
                for (int i=1;i<=size;i++)
                    printf("%02x",out[i]);
                putchar('\n');
            }
        }
    }
    av_free(ctx5);
    av_free(ctx);
    av_free(input);
    return ferror(stdout) != 0;
}
