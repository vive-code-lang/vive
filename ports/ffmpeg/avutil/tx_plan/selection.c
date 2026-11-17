/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/tx_priv.h"

static void record(const void *v, size_t size)
{
    if (fwrite(v,1,size,stdout) != size) exit(2);
}

static void plan(const AVTXContext *node)
{
    const char *name = node->cd_self->name;
    uint32_t size = name ? strlen(name) : 0;
    int shape[] = {node->len,node->inv,node->type,node->nb_sub,node->map_dir};
    record(shape,sizeof(shape)); record(&node->flags,sizeof(node->flags)); record(&size,sizeof(size));
    if (size) record(name,size);
    for (int j=0;j<node->nb_sub;j++) plan(node->sub+j);
}

int main(void)
{
    const int lengths[] = {2,3,4,5,6,7,8,9,12,15,16,20,25,27,30,32,45,60,63,64,75,
                          96,105,112,120,128,180,210,225,240,251,256,480,512,720,
                          960,1024,1920,2048,3840,4096,15360,32768};
    for (int mode=0;mode<2;mode++) {
        av_force_cpu_flags(mode ? -1 : 0);
        for (int type=0; type<AV_TX_NB; type++)
            for (int inv=0;inv<2;inv++) {
                for (unsigned z=0;z<sizeof(lengths)/sizeof(*lengths);z++) {
                    int n=lengths[z], parts[TX_MAX_DECOMPOSITIONS];
                    int k=ff_tx_decompose_length(parts,type,n,inv);
                    record(&k,sizeof(k)); if(k>0) record(parts,k*sizeof(*parts));
                    if (n>512) continue;
                    if ((type==AV_TX_FLOAT_MDCT||type==AV_TX_DOUBLE_MDCT||type==AV_TX_INT32_MDCT) && (n&1)) continue;
                    for (unsigned flags=0;flags<4;flags++) {
                        AVTXContext *ctx=NULL;av_tx_fn fn=NULL;
                        int status=av_tx_init(&ctx,&fn,type,inv,n,NULL,flags);
                        record(&status,sizeof(status));
                        if (status<0) continue;
                        plan(ctx); av_tx_uninit(&ctx);
                    }
                }
            }
    }
    return 0;
}
