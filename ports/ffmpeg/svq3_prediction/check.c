/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/cpu.h"
#include "stock_prediction.h"
#define svq3_mc_dir_part checked_part
#define svq3_mc_dir checked_vector
#define hl_decode_mb checked_reconstruct
#include "svq3_prediction_adapter.h"
#undef hl_decode_mb
#undef svq3_mc_dir
#undef svq3_mc_dir_part

enum { PITCH = 96, ROWS = 96, VECTORS = 13 * 13 };
typedef struct Fixture {
    SVQ3Context s;
    AVCodecContext av;
    AVFrame frames[3];
    _Alignas(32) uint8_t planes[3][3][PITCH * ROWS];
    _Alignas(32) uint8_t edge[20 * PITCH];
    int16_t vectors[3][2][VECTORS][2];
    uint32_t types[9];
} Fixture;

static uint32_t random_word(void)
{
    static uint32_t bits = 3571;
    bits = 1664525 * bits + 1013904223;
    return bits;
}

static void bind(Fixture *f)
{
    SVQ3Context *s = &f->s;
    s->avctx = &f->av;
    s->edge_emu_buffer = f->edge;
    s->cur_pic = &s->frames[0]; s->last_pic = &s->frames[1]; s->next_pic = &s->frames[2];
    for (int pic = 0; pic < 3; ++pic) {
        s->frames[pic].f = &f->frames[pic];
        s->frames[pic].mb_type = f->types;
        for (int dir = 0; dir < 2; ++dir) s->frames[pic].motion_val[dir] = f->vectors[pic][dir];
        for (int plane = 0; plane < 3; ++plane) {
            int stride = plane ? 64 : PITCH;
            f->frames[pic].linesize[plane] = stride;
            f->frames[pic].data[plane] = f->planes[pic][plane] + 20 * stride + 24;
        }
    }
}

static void seed(Fixture *f)
{
    bind(f);
    SVQ3Context *s = &f->s;
    ff_tpeldsp_init(&s->tdsp);
    ff_hpeldsp_init(&s->hdsp, 0);
    ff_videodsp_init(&s->vdsp, 8);
    ff_h264_pred_init(&s->hpc, AV_CODEC_ID_SVQ3, 8, 1);
    ff_h264dsp_init(&s->h264dsp, 8, 1);
    for (int p = 0; p < 3; ++p) {
        for (size_t i = 0; i < sizeof(f->planes[p]); ++i) ((uint8_t *)f->planes[p])[i] = random_word() >> 24;
        for (int i = 0; i < 2 * VECTORS; ++i) {
            int16_t *v = (int16_t *)f->vectors[p];
            v[2*i] = random_word() >> 16; v[2*i+1] = random_word() >> 16;
        }
    }
    for (int i = 0; i < 48; ++i) {
        int at = scan8[i & 15] - scan8[0];
        s->block_offset[i] = 4 * (at & 7) + 4 * f->frames[0].linesize[i >= 16] * (at >> 3);
    }
    s->b_stride = 13; s->h_edge_pos = 48; s->v_edge_pos = 48;
    s->dequant4_coeff[4][0] = 16;
}

static int vector_case(Fixture *a, Fixture *b, unsigned pass, uint8_t *packet)
{
    SVQ3Context *s = &a->s;
    int size = pass % 7, mode = 1 + pass / 7 % 4, dir = pass / 28 % 2, avg = pass / 56 % 2;
    int pattern = pass / 112;
    s->mb_x = random_word() % 3; s->mb_y = random_word() % 3;
    s->frame_num_offset = 1 + random_word() % 100;
    s->prev_frame_num_offset = s->frame_num_offset + 1 + random_word() % 100;
    a->av.flags = pattern & 1 ? AV_CODEC_FLAG_GRAY : 0;
    for (int i = 0; i < 40; ++i) {
        s->ref_cache[dir][i] = (int)(random_word() >> 30) - 2;
        s->mv_cache[dir][i][0] = random_word() >> 16;
        s->mv_cache[dir][i][1] = random_word() >> 16;
    }
    for (int i = 0; i < 128 + AV_INPUT_BUFFER_PADDING_SIZE; ++i)
        packet[i] = pattern % 5 == 0 ? 0 : pattern % 5 == 1 ? 255 : random_word() >> 24;
    init_get_bits(&s->gb_slice, packet, pattern % 3 == 0 ? random_word() % 48 : 1024);
    *b = *a; bind(b);
    int x = svq3_mc_dir(s, size, mode, dir, avg), y = checked_vector(&b->s, size, mode, dir, avg);
    uint8_t sa[24] = {0}, sb[24] = {0};
    vive_ff_load_bits(sa, &s->gb_slice); vive_ff_load_bits(sb, &b->s.gb_slice);
    if (x != y || memcmp(sa,sb,sizeof(sa)) || memcmp(s->mv_cache,b->s.mv_cache,sizeof(s->mv_cache)) ||
        memcmp(a->vectors[0],b->vectors[0],sizeof(a->vectors[0])) || memcmp(a->planes[0],b->planes[0],sizeof(a->planes[0]))) {
        fprintf(stderr,"motion %u shape %d mode %d dir %d avg %d statuses %d,%d\n", pass,size,mode,dir,avg,x,y);
        return -1;
    }
    return x < 0;
}

static int reconstruct_case(Fixture *a, Fixture *b, unsigned pass)
{
    SVQ3Context *s = &a->s;
    static const uint32_t types[] = { MB_TYPE_INTRA4x4, MB_TYPE_INTRA16x16, MB_TYPE_16x16 };
    s->mb_x = pass % 3; s->mb_y = pass / 3 % 3; s->mb_xy = s->mb_y * 3 + s->mb_x;
    a->types[s->mb_xy] = types[pass % 3];
    s->qscale = pass % 32; s->cbp = (pass / 3 % 4) << 4;
    s->intra16x16_pred_mode = pass % 4; s->chroma_pred_mode = pass / 3 % 4;
    for (int i = 0; i < 40; ++i) s->intra4x4_pred_mode_cache[i] = random_word() % 9;
    for (int i = 0; i < sizeof(s->non_zero_count_cache); ++i) s->non_zero_count_cache[i] = random_word() >> 31;
    for (int i = 0; i < sizeof(s->mb) / sizeof(*s->mb); ++i)
        s->mb[i] = (i & 15) || (random_word() & 1) ? (int)(random_word() % 255) - 128 : 0;
    for (int i = 0; i < 16; ++i) s->mb_luma_dc[0][i] = (int)(random_word() % 1023) - 512;
    *b = *a; bind(b);
    hl_decode_mb(s); checked_reconstruct(&b->s);
    if (memcmp(a->planes[0],b->planes[0],sizeof(a->planes[0])) || memcmp(s->mb,b->s.mb,sizeof(s->mb)) ||
        memcmp(s->mb_luma_dc,b->s.mb_luma_dc,sizeof(s->mb_luma_dc))) {
        fprintf(stderr,"reconstruct %u mb %u cbp %d qp %d\n",pass,a->types[s->mb_xy],s->cbp,s->qscale);
        return 1;
    }
    return 0;
}

int main(void)
{
    static Fixture a,b;
    uint8_t packet[128 + AV_INPUT_BUFFER_PADDING_SIZE];
    unsigned bad = 0;
    av_log_set_level(AV_LOG_QUIET);
    av_force_cpu_flags(0);
    seed(&a);
    for (unsigned i = 0; i < 2688; ++i) {
        int failed = vector_case(&a,&b,i,packet);
        if (failed < 0) return 1;
        bad += failed;
    }
    for (unsigned i = 0; i < 384; ++i) if (reconstruct_case(&a,&b,i)) return 1;
    printf("reader %d/%d matched 2688 motion cases (%u invalid) and 384 reconstructions\n",
           !!CACHED_BITSTREAM_READER,!!UNCHECKED_BITSTREAM_READER,bad);
    return 0;
}
