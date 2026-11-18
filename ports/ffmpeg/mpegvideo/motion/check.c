/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavcodec/mpegvideo.h"
#include "libavcodec/mpegvideodec.h"
#include "libavcodec/mpegutils.h"
#include "libavcodec/mpegvideo_dec.c"

enum { STRIDE = 160, PLANE = STRIDE * 128, START = 32 * STRIDE + 32 };
static _Alignas(64) uint8_t ref[2][3*PLANE], dst[3*PLANE], edge[STRIDE*64], overlap[STRIDE*48];
static uint32_t types[16];
static int16_t field[48][2];

static void setup(MPVContext *s, MPVPicture *pic, uint8_t *reference[3])
{
    s->cur_pic.ptr = pic;
    s->width = s->h_edge_pos = s->height = s->v_edge_pos = 48;
    s->mb_width = s->mb_height = 3; s->mb_stride = 4; s->b8_stride = 8;
    s->linesize = s->uvlinesize = STRIDE;
    s->sc.edge_emu_buffer = edge; s->sc.obmc_scratchpad = overlap;
    s->cur_pic.mb_type = types; s->cur_pic.motion_val[0] = field;
    for (int p = 0; p < 3; p++) {
        reference[p] = ref[0] + p * PLANE + START;
        pic->f->data[p] = ref[1] + p * PLANE + START;
        s->dest[p] = dst + p * PLANE + START;
    }
    for (int i = 0; i < 3 * PLANE; i++) {
        ref[0][i] = i * 7 + (i / STRIDE) * (i % STRIDE);
        ref[1][i] = 37 - i * 17 + i / STRIDE;
    }
}

static void state(MPVContext *s, int k)
{
    int family = k % 3;
    s->out_format = (int[]){FMT_MPEG1, FMT_H261, FMT_H263}[family];
    s->codec_id = (enum AVCodecID[]){AV_CODEC_ID_MPEG2VIDEO, AV_CODEC_ID_H261, AV_CODEC_ID_MPEG4}[family];
    s->mv_type = family == 0 ? (int[]){0,2,3,4}[k / 3 % 4] : family == 1 ? 0 : (int[]){0,1,3}[k / 3 % 3];
    s->picture_structure = family == 0 && s->mv_type ? 1 + k / 13 % 3 : PICT_FRAME;
    s->first_field = !!(k & 16); s->pict_type = k & 32 ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_P;
    s->obmc = family == 2 && k % 8 == 4;
    s->quarter_sample = family == 2 && !s->obmc && k % 2;
    s->avctx->flags = k % 11 == 4 ? AV_CODEC_FLAG_GRAY : 0;
    s->chroma_y_shift = family || k / 3 % 3 == 0;
    s->chroma_x_shift = s->chroma_y_shift || k / 3 % 3 == 1;
    s->mb_x = k / 5 % 3; s->mb_y = k / 11 % 3;
    s->workaround_bugs = (k & 1 ? FF_BUG_IEDGE : 0) | (k & 2 ? FF_BUG_QPEL_CHROMA2 : 0) |
                         (k & 4 ? FF_BUG_QPEL_CHROMA : 0) | (k & 8 ? FF_BUG_HPEL_CHROMA : 0);
    for (int p = 0; p < 3; p++)
        s->cur_pic.linesize[p] = STRIDE * (s->picture_structure == PICT_FRAME ? 1 : 2);
    for (int d = 0; d < 2; d++) {
        for (int j = 0; j < 2; j++) s->field_select[d][j] = (k + d + j) & 1;
        for (int j = 0; j < 4; j++) {
            s->mv[d][j][0] = (k * 7 + j * 3 + d) % 25 - 12;
            s->mv[d][j][1] = (k * 9 + j * 5 - d + 33) % 33 - 16;
        }
    }
    for (int i = 0; i < 16; i++) types[i] = (i + k) % 3 == 0 ? 1 : 8;
    for (int i = 0; i < 48; i++) for (int d = 0; d < 2; d++) field[i][d] = (i + k + d * 9) % 17 - 8;
}

int main(void)
{
    MPVContext *s = av_mallocz(sizeof(*s));
    AVCodecContext *av = avcodec_alloc_context3(NULL);
    MPVPicture pic = {0};
    uint8_t *reference[3];
    s->avctx = av; pic.f = av_frame_alloc(); setup(s, &pic, reference);
    av_log_set_level(AV_LOG_QUIET);
    int total = 0, overlaps = 0, reduced = 0;
    for (int cpu = 0; cpu < 2; cpu++) {
        av_force_cpu_flags(cpu ? -1 : 0);
        ff_hpeldsp_init(&s->hdsp, 0); ff_qpeldsp_init(&s->qdsp); ff_videodsp_init(&s->vdsp, 8);
        ff_h264chroma_init(&s->h264chroma, 8);
        s->h264chroma.avg_h264_chroma_pixels_tab[3] = avg_h264_chroma_mc1;
        s->h264chroma.put_h264_chroma_pixels_tab[3] = put_h264_chroma_mc1;
        for (int k = 0; k < 1536; k++) {
            av->lowres = 0;
            state(s, k);
            memset(dst, 67, sizeof(dst)); memset(edge, 19, sizeof(edge)); memset(overlap, 11, sizeof(overlap));
            const op_pixels_func (*half)[4] = k & 8 ? s->hdsp.avg_pixels_tab : s->hdsp.put_pixels_tab;
            const qpel_mc_func (*quarter)[16] = k & 8 ? s->qdsp.avg_qpel_pixels_tab : s->qdsp.put_qpel_pixels_tab;
            ff_mpv_motion(s, s->dest[0], s->dest[1], s->dest[2], k / 9 % 2, reference, half, quarter);
            for (int p = 0; p < 3; p++)
                for (int y = 0; y < 34; y++) fwrite(s->dest[p] + y * STRIDE, 24, 1, stdout);
            total++; overlaps += !!s->obmc && s->pict_type != AV_PICTURE_TYPE_B;
            av->lowres = 1 + k / 11 % 3;
            memset(dst, 67, sizeof(dst)); memset(edge, 19, sizeof(edge));
            const h264_chroma_mc_func *low = k & 8 ? s->h264chroma.avg_h264_chroma_pixels_tab :
                                                      s->h264chroma.put_h264_chroma_pixels_tab;
            MPV_motion_lowres(s, s->dest[0], s->dest[1], s->dest[2], k / 9 % 2, reference, low);
            for (int p = 0; p < 3; p++)
                for (int y = 0; y < 18; y++) fwrite(s->dest[p] + y * STRIDE, 16, 1, stdout);
            reduced++;
        }
    }
    av_frame_free(&pic.f); avcodec_free_context(&av); av_free(s);
    fprintf(stderr, "%d native predictions, %d overlapped and %d reduced predictions\n", total, overlaps, reduced);
    return !overlaps;
}
