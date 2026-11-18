/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "libavutil/des.h"
#include <stdio.h>
#include <string.h>

int main(void)
{
    uint64_t storage[32];
    uint8_t *data = (uint8_t *)storage;
    AVDES ctx;
    for (int bits = 64; bits <= 192; bits += 128) {
        for (int action = 0; action < 5; action++) {
            for (int offset = -5; offset <= 5; offset++) {
                for (int n = 0; n <= 12; n++) {
                    for (int i=0; i<sizeof(storage); i++)
                        data[i] = (i*n + 3*offset) ^ (bits + action*53);
                    memset(&ctx, 0, sizeof(ctx));
                    if (av_des_init(&ctx, data, bits, action & 1))
                        return 1;
                    uint8_t *dst = data+64, *src = dst+offset*8;
                    if (action == 4)
                        av_des_mac(&ctx,dst,src,n);
                    else
                        av_des_crypt(&ctx,dst,src,n,action >= 2 ? data : NULL,action & 1);
                    fwrite(storage, sizeof(storage), 1, stdout);
                    fwrite(ctx.round_keys, sizeof(ctx.round_keys), 1, stdout);
                }
            }
        }
    }
    return ferror(stdout) != 0;
}
