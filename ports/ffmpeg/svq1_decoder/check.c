/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/cpu.h"
#include "stock_blocks.h"
#define svq1_decode_block_intra checked_intra
#define svq1_decode_delta_block checked_delta
#include "svq1_decoder_adapter.h"
#undef svq1_decode_block_intra
#undef svq1_decode_delta_block

static uint32_t rng(void)
{
    static uint32_t r = 2213;
    r = r * 1664525U + 1013904223U;
    return r;
}

static const VLCElem *native_book(unsigned n, size_t *count)
{
    if (!n) { *count = FF_ARRAY_ELEMS(svq1_block_type); return svq1_block_type; }
    if (n == 1) { *count = FF_ARRAY_ELEMS(svq1_motion_component); return svq1_motion_component; }
    if (n == 14) { *count = FF_ARRAY_ELEMS(svq1_intra_mean); return svq1_intra_mean; }
    if (n == 15) { *count = FF_ARRAY_ELEMS(svq1_inter_mean); return svq1_inter_mean; }
    if (n < 8) {
        n -= 2;
        *count = svq1_inter_multistage[n] - svq1_intra_multistage[n];
        return svq1_intra_multistage[n];
    }
    n -= 8;
    const VLCElem *end = n == 5 ? svq1_intra_multistage[0] + 196 : svq1_intra_multistage[n + 1];
    *count = end - svq1_inter_multistage[n];
    return svq1_inter_multistage[n];
}

static void put(uint8_t *p, unsigned *at, unsigned value, unsigned width)
{
    while (width--) {
        p[*at / 8] |= ((value >> width) & 1U) << (7 - *at % 8);
        ++*at;
    }
}

static unsigned packet(uint8_t *p, unsigned seq, int delta, int *buggy)
{
    unsigned pos = 0, kind = delta ? seq % 4 : 3;
    *buggy = (seq / 4) % 2;
    memset(p, 0, 512 + AV_INPUT_BUFFER_PADDING_SIZE);
    if (seq % 11 == 0) {
        unsigned n = 1 + rng() % 256;
        for (unsigned i = 0; i < n; ++i) p[i] = rng() >> 24;
        return 1 + rng() % (8 * n);
    }
    if (delta) {
        put(p, &pos, ff_svq1_block_type_vlc[kind][0], ff_svq1_block_type_vlc[kind][1]);
        if (!kind) return pos;
        unsigned mvs = kind == 1 ? 2 : kind == 2 ? 8 : 0;
        for (unsigned i = 0; i < mvs; ++i) {
            unsigned d = rng() % 33;
            put(p,&pos,ff_mvtab[d][0],ff_mvtab[d][1]);
            if (d) put(p,&pos,rng() >> 31,1);
        }
    }
    unsigned pending = 1;
    for (int level = 5; level >= 0; --level) {
        unsigned children = 0;
        for (unsigned node = 0; node < pending; ++node) {
            if (level) {
                int split = seq % 5 == 0 || (rng() >> 29) < 5;
                put(p,&pos,split,1);
                if (split) { children += 2; continue; }
            }
            unsigned stages = level >= 4 && seq % 13 ? rng() % 2 : rng() % 8;
            const uint8_t *stage = kind == 3 ? ff_svq1_intra_multistage_vlc[level][stages] : ff_svq1_inter_multistage_vlc[level][stages];
            put(p,&pos,stage[0],stage[1]);
            if (!stages) continue;
            unsigned mean = rng() % (kind == 3 ? 256 : 512);
            if (kind != 3 && seq % 3 == 0) mean = 128 + 256 * (node & 1);
            const uint16_t *mean_code = kind == 3 ? ff_svq1_intra_mean_vlc[mean] : ff_svq1_inter_mean_vlc[mean];
            put(p,&pos,mean_code[0],mean_code[1]);
            for (unsigned i=1; i<stages; ++i) put(p,&pos,rng() >> 28,4);
        }
        pending = children;
    }
    return seq % 17 ? pos : 1 + rng() % pos;
}

int main(void)
{
    uint8_t packet_data[512 + AV_INPUT_BUFFER_PADDING_SIZE], a[64 * 48], b[sizeof(a)], prev[sizeof(a)];
    HpelDSPContext dsp; int refusals = 0;
    av_force_cpu_flags(0); ff_hpeldsp_init(&dsp,0); svq1_static_init(); svq1_build_books();
    size_t filled = 0;
    for (unsigned i=0; i<16; ++i) {
        size_t n; const VLCElem *expected = native_book(i,&n);
        if ((size_t)AV_RL32(svq1_roots+4*i) != filled || memcmp(expected,svq1_cells+filled,n*sizeof(*expected))) {
            fprintf(stderr,"unexpected VLC book %u\n",i); return 1;
        }
        filled += n;
    }
    for (unsigned n=0; n<4096; ++n) {
        int delta = n & 1, buggy;
        unsigned len = packet(packet_data,n/2,delta,&buggy);
        /* A truncated AVPacket ends here; its required padding is zero. */
        unsigned bytes = (len + 7) / 8;
        memset(packet_data + bytes, 0, sizeof(packet_data) - bytes);
        GetBitContext ga,gb; init_get_bits(&ga,packet_data,len); gb=ga;
        int pitch = n & 4 ? -64 : 64, base = pitch<0 ? 47 * 64 : 0, x = 16 * (rng()%3), y=16*(rng()%3);
        int dst = base+x+y*pitch;
        for (size_t i=0; i<sizeof(a); ++i) { a[i] = rng() >> 24; prev[i] = rng() >> 24; }
        memcpy(b,a,sizeof(a)); svq1_pmv ma[9],mb[9];
        for (int i=0;i<9;++i) { ma[i].x=(int)(rng()>>26)-32;ma[i].y=(int)(rng()>>26)-32; }
        memcpy(mb,ma,sizeof(ma));
        int ra=delta ? svq1_decode_delta_block(NULL,&dsp,&ga,a+dst,prev+base,pitch,ma,x,y,48,48,buggy) : svq1_decode_block_intra(&ga,a+dst,pitch);
        int rb=delta ? checked_delta(NULL,&dsp,&gb,b+dst,prev+base,pitch,mb,x,y,48,48,buggy) : checked_intra(&gb,b+dst,pitch);
        uint8_t sa[24]={0},sb[24]={0}; vive_ff_load_bits(sa,&ga);vive_ff_load_bits(sb,&gb);
        if(ra!=rb||memcmp(sa,sb,sizeof(sa))||memcmp(ma,mb,sizeof(ma))||memcmp(a,b,sizeof(a))) {
            fprintf(stderr,"block %u bits %u inter %d x/y %d/%d pitch %d return %d/%d state %d motion %d pixels %d\n",n,len,delta,x,y,pitch,ra,rb,!!memcmp(sa,sb,sizeof(sa)),!!memcmp(ma,mb,sizeof(ma)),!!memcmp(a,b,sizeof(a)));return 1;
        }
        refusals += ra!=0;
    }
    printf("reader %d/%d: %zu VLC cells and 4096 intra/inter blocks including %d refusals matched stock\n",!!CACHED_BITSTREAM_READER,!!UNCHECKED_BITSTREAM_READER,filled,refusals);
    return 0;
}
