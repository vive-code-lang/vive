/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavutil/internal.h"
#include "libavutil/internal.h"
#define encode_q_branch2 stock_tree
#define encode_blocks stock_raster
#include "libavcodec/snowenc.c"
#undef encode_blocks
#undef encode_q_branch2
#include "blocks_adapter.h"

static uint32_t state=0x8ac207c1;
static unsigned next(void) { state ^= state<<13; state ^= state>>17; state ^= state<<5; return state; }

int main(void)
{
    static SnowEncContext enc[2];
    AVCodecContext av={0};
    BlockNode grid[2][256];
    uint8_t output[2][8192];
    unsigned total=0;
    av_log_set_level(AV_LOG_QUIET);
    for (int i=0;i<MAX_REF_FRAMES;i++)
        for (int j=0;j<MAX_REF_FRAMES;j++) ff_scale_mv_ref[i][j]=256*(i+1)/(j+1);
    for (unsigned n=0;n<2048;n++) {
        int w=1+next()%4,h=1+next()%4,depth=n%3,refs=1+next()%8;
        int count=(w*h)<<(2*depth),capacity=n%17 ? sizeof(output[0]):500;
        memset(grid,0,sizeof(grid)); memset(output,0xa5,sizeof(output));
        for (int i=0;i<count;i++) {
            BlockNode fresh={.mx=next(),.my=next(),.ref=next()%refs,.level=next()%(depth+1),
                             .color={next(),next(),next()},.type=next()%4};
            grid[0][i]=i && (next()&3)==0 ? grid[0][i-1] : fresh;
            grid[1][i]=grid[0][i];
        }
        for (int side=0;side<2;side++) {
            SnowContext *s=&enc[side].com;
            s->avctx=&av; s->b_width=w; s->b_height=h; s->block_max_depth=depth;
            s->nb_planes=(n & 1) ? 3:1; s->keyframe=n%13==0;
            s->ref_frames=refs; s->block=grid[side]; enc[side].motion_est=FF_ME_ITER;
            ff_init_range_encoder(&s->c,output[side],capacity);
            ff_build_rac_states(&s->c,0.05*(1LL<<32),248);
            memset(s->block_state,128,sizeof(s->block_state));
            if (n & 2) {
                if (side) encode_blocks(&enc[side],0); else stock_raster(&enc[side],0);
            } else {
                int level=depth && (n & 4) ? 1:0;
                if (side) encode_q_branch2(s,level,0,0); else stock_tree(s,level,0,0);
            }
        }
        SnowContext *a=&enc[0].com,*b=&enc[1].com;
        if (a->c.low!=b->c.low || a->c.range!=b->c.range || a->c.outstanding_byte!=b->c.outstanding_byte ||
            a->c.outstanding_count!=b->c.outstanding_count || a->c.bytestream-output[0]!=b->c.bytestream-output[1] ||
            memcmp(a->block_state,b->block_state,sizeof(a->block_state)) ||
            memcmp(grid[0],grid[1],sizeof(grid[0])) || memcmp(output[0],output[1],sizeof(output[0]))) {
            fprintf(stderr,"Snow wire tree %u differs at %td/%td bytes\n",n,a->c.bytestream-output[0],b->c.bytestream-output[1]);
            return 1;
        }
        total+=a->c.bytestream-output[0];
    }
    printf("2048 Snow wire trees and raster passes matched all coding state and %u emitted bytes\n",total);
    return 0;
}
