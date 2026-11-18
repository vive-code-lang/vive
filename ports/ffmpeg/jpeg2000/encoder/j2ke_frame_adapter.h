/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "j2ke.h"

bool ff_vive_j2ke_encode_tile(uint64_t handle, uint64_t index, uint8_t *out,
                              size_t len, uint64_t at, uint64_t *next, uint64_t *status)
{
    Jpeg2000EncoderContext *s = (void *)(uintptr_t)handle;
    s->buf = out + at;
    *status = (uint64_t)(int64_t)encode_tile(s, &s->tile[index], index);
    *next = s->buf - out;
    return true;
}

static int encode_frame(AVCodecContext *avctx, AVPacket *pkt, const AVFrame *pict,
                        int *got_packet)
{
    Jpeg2000EncoderContext *s = avctx->priv_data;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(avctx->pix_fmt);
    const Jpeg2000CodingStyle *style = &s->codsty;
    const Jpeg2000QuantStyle *quant = &s->qntsty;
    int wide = s->cbps[0] > 8;
    int pal = avctx->pix_fmt == AV_PIX_FMT_PAL8;
    int tiles = s->numXtiles * s->numYtiles;
    uint64_t used, status;
    uint8_t config[] = { s->cbps[0], s->cbps[1], s->cbps[2], s->cbps[3],
                         s->chroma_shift[0], s->chroma_shift[1], s->sop, s->eph,
                         style->nreslevels, style->log2_cblk_width, style->log2_cblk_height,
                         style->transform, s->prog, quant->quantsty, quant->nguardbits };
    int ret = ff_alloc_packet(avctx, pkt, avctx->width * avctx->height * 9 + FF_INPUT_BUFFER_MIN_SIZE);
    if (ret < 0)
        return ret;
    s->buf_start = s->buf = pkt->data;
    s->buf_end = pkt->data + pkt->size;
    s->picture = pict;
    s->lambda = pict->quality * LAMBDA_SCALE;

    for (int t = 0; t < tiles; t++) {
        for (int c = 0; c < s->ncomponents; c++) {
            Jpeg2000Component *comp = &s->tile[t].comp[c];
            int p = s->planar ? s->comp_remap[c] : 0;
            int step = s->planar ? 1 : s->ncomponents;
            int offset = s->planar ? 0 : c;
            int width = comp->coord[0][1] - comp->coord[0][0];
            int height = comp->coord[1][1] - comp->coord[1][0];
            size_t line = (size_t)width * step * (wide + 1);
            const uint8_t *start = pict->data[p] + (ptrdiff_t)comp->coord[1][0] * pict->linesize[p]
                                  + (size_t)comp->coord[0][0] * step * (wide + 1);
            for (int y = 0; y < height; y++) {
                if (!vive_j2ke_copy(start + (ptrdiff_t)y * pict->linesize[p], line,
                                    (uint8_t *)(comp->i_data + (size_t)y * width), width * sizeof(int),
                                    width, s->cbps[c], wide, offset, step, HAVE_BIGENDIAN))
                    return -1;
            }
        }
    }
    reinit(s);
    if (!vive_j2ke_frame((uintptr_t)s, pkt->data, pkt->size, config, sizeof(config),
                         quant->expn, sizeof(quant->expn), (const uint8_t *)quant->mant, sizeof(quant->mant),
                         pal ? pict->data[1] : NULL, pal ? AVPALETTE_SIZE : 0,
                         (const uint8_t *)LIBAVCODEC_IDENT,
                         avctx->flags & AV_CODEC_FLAG_BITEXACT ? 0 : strlen(LIBAVCODEC_IDENT),
                         s->width, s->height, s->tile_width, s->tile_height, tiles,
                         s->ncomponents, s->nlayers, s->format == CODEC_JP2,
                         !!(desc->flags & AV_PIX_FMT_FLAG_RGB), pal, HAVE_BIGENDIAN, &used, &status))
        return -1;
    if (status)
        return (int)(int64_t)status;
    s->buf = pkt->data + used;
    pkt->size = used;
    *got_packet = 1;
    av_log(avctx, AV_LOG_DEBUG, "end\n");
    return 0;
}
