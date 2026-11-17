/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/mpegvideo.h"
#include "libavcodec/mpegvideodec.h"

static uint8_t planes[3][8192];
static int16_t coeffs[12][64];
static int callbacks;

static void transform(int op, uint8_t *dst, ptrdiff_t stride, int16_t *block)
{
    int n = ((uintptr_t)block - (uintptr_t)coeffs) / sizeof(coeffs[0]);
    uintptr_t pos = (uintptr_t)dst - (uintptr_t)&planes[0][0];
    int row[] = {op, n, pos / sizeof(planes[0]), pos % sizeof(planes[0]), stride, block[0]};
    fwrite(row, sizeof(row), 1, stdout);
    dst[0] = block[0];
    callbacks++;
}
static void put(uint8_t *dst, ptrdiff_t stride, int16_t *block) { transform(1, dst, stride, block); }
static void add(uint8_t *dst, ptrdiff_t stride, int16_t *block) { transform(2, dst, stride, block); }
static void unquant(const MPVContext *c, int16_t *b, int n, int q)
{
    int row[] = {3, n, q};
    fwrite(row, sizeof(row), 1, stdout);
    b[0] += q;
    callbacks++;
}

int main(void)
{
    MPVContext *s = av_mallocz(sizeof(*s));
    AVCodecContext *av = avcodec_alloc_context3(NULL);
    int8_t scales[20];
    uint8_t skips[20];
    s->avctx = av; s->cur_pic.qscale_table = scales; s->mbskip_table = skips;
    s->mb_x = 2; s->mb_y = 1; s->mb_stride = 5; s->mb_height = 4; s->mb_width = 4;
    s->idsp.idct_put = put; s->idsp.idct_add = add; s->dct_unquantize_intra = unquant;
    s->qscale = 11; s->chroma_qscale = 7;
    for (int k = 0; k < 6144; k++) {
        av->lowres = (k / 5) % 4;
        av->flags = (k & 8) ? AV_CODEC_FLAG_GRAY : 0;
        av->skip_idct = (int[]){-16, 0, 8, 16, 32, 48}[(k / 11) % 6];
        s->out_format = (k & 1) ? FMT_MPEG1 : FMT_H263;
        s->codec_id = (k & 1) ? AV_CODEC_ID_MPEG2VIDEO : AV_CODEC_ID_H263;
        s->mb_intra = !!(k & 2);
        s->dct_unquantize_inter = (k & 4) ? unquant : NULL;
        s->pict_type = 1 + k % 3;
        s->mb_skipped = s->pict_type != AV_PICTURE_TYPE_I && (k & 32);
        s->cur_pic.reference = !!(k & 64);
        s->chroma_y_shift = (k % 3 == 0) || (!s->mb_intra && s->dct_unquantize_inter);
        s->chroma_x_shift = s->chroma_y_shift || k % 3 == 1;
        s->interlaced_dct = (k >> 7) & 1;
        int sign = (k & 256) ? -1 : 1;
        s->cur_pic.linesize[0] = 96 * sign;
        s->cur_pic.linesize[1] = s->cur_pic.linesize[2] = (s->chroma_x_shift ? 48 : 96) * sign;
        for (int p = 0; p < 3; p++) s->dest[p] = planes[p] + 4096;
        for (int n = 0; n < 12; n++) {
            s->block_last_index[n] = (k + 3 * n) % 7 < 3 ? -1 : (k + n) % 64;
            coeffs[n][0] = 7 + n;
        }
        memset(scales, 91, sizeof(scales)); memset(skips, 92, sizeof(skips));
        ff_mpv_reconstruct_mb(s, coeffs);
        int row[] = {s->mb_skipped, scales[7], skips[7], callbacks};
        fwrite(row, sizeof(row), 1, stdout);
    }
    fprintf(stderr, "6144 shared macroblocks, %d native transform and dequant callbacks\n", callbacks);
    avcodec_free_context(&av); av_free(s);
    return !callbacks;
}
