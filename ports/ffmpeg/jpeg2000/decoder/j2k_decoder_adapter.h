/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg jpeg2000dec.c, Kamil Nowosad, Nicolas Bertrand and Caleb Etemesi.
 * Expose typed FFmpeg objects to the Surface frame and tile traversals.
 */
#include "vive_j2k_decoder.h"
#include "plane_span.h"

static AVFrame *frame_ref(uint64_t frame)
{
    return (AVFrame *)(uintptr_t)frame;
}

bool ff_vive_j2kd_geometry(uint64_t ctx, uint64_t *columns, uint64_t *tw, uint64_t *th, uint64_t *tx,
                            uint64_t *ty, uint64_t *ix, uint64_t *iy, uint64_t *width, uint64_t *height,
                            uint64_t *reduce, uint64_t *ht, uint64_t *lossy, uint64_t *htstyle)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    *columns = s->numXtiles;
    *tw = s->tile_width;
    *th = s->tile_height;
    *tx = s->tile_offset_x;
    *ty = s->tile_offset_y;
    *ix = s->image_offset_x;
    *iy = s->image_offset_y;
    *width = s->width;
    *height = s->height;
    *reduce = s->reduction_factor;
    *ht = s->isHT;
    *lossy = s->Ccap15_b05;
    *htstyle = s->Ccap15_b14_15;
    return true;
}

static void rectangle(int coord[2][2], int x0, int x1, int y0, int y1)
{
    coord[0][0] = x0;
    coord[0][1] = x1;
    coord[1][0] = y0;
    coord[1][1] = y1;
}

bool ff_vive_j2kd_set_tile(uint64_t ctx, uint64_t tile, uint64_t x0, uint64_t x1, uint64_t y0, uint64_t y1)
{
    rectangle(decoder(ctx)->tile[tile].coord, x0, x1, y0, y1);
    return true;
}

bool ff_vive_j2kd_sampling(uint64_t ctx, uint64_t tile, uint64_t i, uint64_t *dx, uint64_t *dy,
                           uint64_t *init, uint64_t *transform, uint64_t *block_style)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    const Jpeg2000CodingStyle *style = &s->tile[tile].codsty[i];
    *dx = s->cdx[i];
    *dy = s->cdy[i];
    *init = style->init;
    *transform = style->transform;
    *block_style = style->cblk_style;
    return true;
}

bool ff_vive_j2kd_set_rect(uint64_t ctx, uint64_t tile, uint64_t i, uint64_t a, uint64_t b, uint64_t c,
                           uint64_t d, uint64_t x0, uint64_t x1, uint64_t y0, uint64_t y1)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    Jpeg2000Component *comp = &s->tile[tile].comp[i];
    rectangle(comp->coord_o, a, b, c, d);
    rectangle(comp->coord, x0, x1, y0, y1);
    if (!comp->roi_shift) comp->roi_shift = s->roi_shift[i];
    return true;
}

bool ff_vive_j2kd_init_component(uint64_t ctx, uint64_t tile, uint64_t i, uint64_t *rc)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    Jpeg2000Tile *t = &s->tile[tile];
    *rc = ff_jpeg2000_init_component(&t->comp[i], &t->codsty[i], &t->qntsty[i],
                                      s->cbps[i], s->cdx[i], s->cdy[i], s->avctx);
    return true;
}

bool ff_vive_j2kd_layout_error(uint64_t ctx, const uint8_t *msg, size_t len)
{
    av_log(decoder(ctx)->avctx, AV_LOG_ERROR, "%s", (const char *)msg);
    return true;
}

bool ff_vive_j2kd_allocated(uint64_t ctx, uint64_t *tiles, uint64_t *components)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    *tiles = s->numXtiles * s->numYtiles;
    *components = s->ncomponents;
    return true;
}

bool ff_vive_j2kd_finish_headers(uint64_t ctx, uint64_t pos, uint64_t *components, uint64_t *tiles)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    s->g.buffer = s->g.buffer_start + pos;
    if (s->sar.num && s->sar.den) s->avctx->sample_aspect_ratio = s->sar;
    s->sar = (AVRational){0};
    return ff_vive_j2kd_allocated(ctx, tiles, components);
}

bool ff_vive_j2kd_prepare_frame(uint64_t ctx, uint64_t frame, uint64_t *rc)
{
    *rc = ff_thread_get_buffer(decoder(ctx)->avctx, frame_ref(frame), 0);
    return true;
}

bool ff_vive_j2kd_tile_present(uint64_t ctx, uint64_t tile, uint64_t *ok)
{
    *ok = !!decoder(ctx)->tile[tile].comp;
    return true;
}

bool ff_vive_j2kd_packets(uint64_t ctx, uint64_t tile, uint64_t *rc)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    *rc = jpeg2000_decode_packets(s, &s->tile[tile]);
    return true;
}

bool ff_vive_j2kd_reversible(uint64_t ctx, uint64_t i, uint64_t *yes)
{
    *yes = decoder(ctx)->codsty[i].transform == FF_DWT53;
    return true;
}

/* execute2 lends each independent tile its own Tier-1 working memory. */
typedef struct J2kTileWork {
    Jpeg2000T1Context t1;
    Jpeg2000DecoderContext *s;
    Jpeg2000Tile *tile;
    AVFrame *frame;
    Jpeg2000Component *comp;
    Jpeg2000CodingStyle *style;
    Jpeg2000QuantStyle *quant;
} J2kTileWork;

static J2kTileWork *tile_work(uint64_t job)
{
    return (J2kTileWork *)(uintptr_t)job;
}

bool ff_vive_j2kd_select(uint64_t job, uint64_t i, uint64_t *levels, uint64_t *transform,
                         uint64_t *roi, uint64_t *guards)
{
    J2kTileWork *w = tile_work(job);
    w->style = &w->tile->codsty[i];
    w->quant = &w->tile->qntsty[i];
    w->comp = &w->tile->comp[i];
    w->t1.stride = (1 << w->style->log2_cblk_width) + 2;
    *levels = w->style->nreslevels2decode;
    *transform = w->style->transform;
    *roi = w->comp->roi_shift;
    *guards = w->quant->nguardbits;
    return true;
}

bool ff_vive_j2kd_level(uint64_t job, uint64_t i, uint64_t *level, uint64_t *bands, uint64_t *precincts)
{
    Jpeg2000ResLevel *r = &tile_work(job)->comp->reslevel[i];
    *level = (uintptr_t)r;
    *bands = r->nbands;
    *precincts = r->num_precincts_x * r->num_precincts_y;
    return true;
}

bool ff_vive_j2kd_band(uint64_t job, uint64_t level, uint64_t i, uint64_t sub, uint64_t *band,
                       uint64_t *x, uint64_t *y, uint64_t *nonempty, uint64_t *exp)
{
    Jpeg2000ResLevel *r = (Jpeg2000ResLevel *)(uintptr_t)level;
    Jpeg2000Band *b = &r->band[i];
    *band = (uintptr_t)b;
    *x = b->coord[0][0];
    *y = b->coord[1][0];
    *nonempty = b->coord[0][0] != b->coord[0][1] && b->coord[1][0] != b->coord[1][1];
    *exp = tile_work(job)->quant->expn[sub];
    return true;
}

bool ff_vive_j2kd_bad_precision(uint64_t job, uint64_t value)
{
    avpriv_request_sample(tile_work(job)->s->avctx, "M_b (%d) > 31", (int)value);
    return true;
}

bool ff_vive_j2kd_precinct(uint64_t band, uint64_t i, uint64_t *precinct, uint64_t *count)
{
    Jpeg2000Band *b = (Jpeg2000Band *)(uintptr_t)band;
    Jpeg2000Prec *p = &b->prec[i];
    *precinct = (uintptr_t)p;
    *count = p->nb_codeblocks_width * p->nb_codeblocks_height;
    return true;
}

bool ff_vive_j2kd_block(uint64_t precinct, uint64_t i, uint64_t *block, uint64_t *x, uint64_t *y,
                        uint64_t *width, uint64_t *height, uint64_t *ht)
{
    Jpeg2000Prec *p = (Jpeg2000Prec *)(uintptr_t)precinct;
    Jpeg2000Cblk *c = &p->cblk[i];
    *block = (uintptr_t)c;
    *x = c->coord[0][0];
    *y = c->coord[1][0];
    *width = c->coord[0][1] - c->coord[0][0];
    *height = c->coord[1][1] - c->coord[1][0];
    *ht = c->modes & JPEG2000_CTSY_HTJ2K_F;
    return true;
}

bool ff_vive_j2kd_mq(uint64_t job, uint64_t block, uint64_t width, uint64_t height, uint64_t orient,
                     uint64_t roi, uint64_t mag, uint64_t *coded)
{
    J2kTileWork *w = tile_work(job);
    *coded = decode_cblk(w->s, w->style, &w->t1, (Jpeg2000Cblk *)(uintptr_t)block,
                         width, height, orient, roi, mag);
    return true;
}

bool ff_vive_j2kd_ht(uint64_t job, uint64_t block, uint64_t width, uint64_t height,
                     uint64_t roi, uint64_t mag, uint64_t *coded)
{
    J2kTileWork *w = tile_work(job);
    *coded = ff_jpeg2000_decode_htj2k(w->s, w->style, &w->t1, (Jpeg2000Cblk *)(uintptr_t)block,
                                      width, height, mag, roi);
    return true;
}

bool ff_vive_j2kd_dequant(uint64_t job, uint64_t band, uint64_t block, uint64_t x, uint64_t y,
                          uint64_t transform, uint64_t mag)
{
    J2kTileWork *w = tile_work(job);
    Jpeg2000Band *b = (Jpeg2000Band *)(uintptr_t)band;
    Jpeg2000Cblk *c = (Jpeg2000Cblk *)(uintptr_t)block;
    if (transform == FF_DWT97)
        dequantization_float(x, y, c, w->comp, &w->t1, b, mag);
    else if (transform == FF_DWT97_INT)
        dequantization_int_97(x, y, c, w->comp, &w->t1, b, mag);
    else
        dequantization_int(x, y, c, w->comp, &w->t1, b, mag);
    return true;
}

static void *plane_data(Jpeg2000Component *c, int floating)
{
    return floating ? (void *)c->f_data : (void *)c->i_data;
}

bool ff_vive_j2kd_reconstruct(uint64_t job, uint64_t transform)
{
    Jpeg2000Component *c = tile_work(job)->comp;
    ff_dwt_decode(&c->dwt, plane_data(c, transform == FF_DWT97));
    return true;
}

bool ff_vive_j2kd_plane(uint64_t job, uint64_t i, uint64_t *transform,
                        uint64_t *x0, uint64_t *y0, uint64_t *x1, uint64_t *y1)
{
    Jpeg2000Tile *t = tile_work(job)->tile;
    const Jpeg2000Component *c = &t->comp[i];
    *transform = t->codsty[i].transform;
    *x0 = c->coord[0][0];
    *x1 = c->coord[0][1];
    *y0 = c->coord[1][0];
    *y1 = c->coord[1][1];
    return true;
}

bool ff_vive_j2kd_mismatch(uint64_t job, uint64_t coords)
{
    av_log(tile_work(job)->s->avctx, AV_LOG_ERROR, "%s mismatch, MCT not supported\n",
           coords ? "Coords" : "Transforms");
    return true;
}

bool ff_vive_j2kd_transform(uint64_t job, uint64_t which, uint64_t count)
{
    J2kTileWork *w = tile_work(job);
    Jpeg2000Component *c = w->tile->comp;
    int f = which == FF_DWT97;
    w->s->dsp.mct_decode[which](plane_data(c,f), plane_data(c+1,f), plane_data(c+2,f), count);
    return true;
}

bool ff_vive_j2kd_destination(uint64_t job, uint64_t *planar, uint64_t *channels, uint64_t *depth,
                              uint64_t *full, uint64_t *x, uint64_t *y)
{
    J2kTileWork *w = tile_work(job);
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(w->s->avctx->pix_fmt);
    int fmt = w->frame->format;
    *planar = !!(d->flags & AV_PIX_FMT_FLAG_PLANAR);
    *channels = d->nb_components;
    *depth = w->s->precision;
    *full = fmt == AV_PIX_FMT_XYZ12 || fmt == AV_PIX_FMT_RGB48 || fmt == AV_PIX_FMT_RGBA64 || fmt == AV_PIX_FMT_GRAY16;
    *x = w->s->image_offset_x;
    *y = w->s->image_offset_y;
    return true;
}

bool ff_vive_j2kd_source(uint64_t job, uint64_t i, uint64_t *dx, uint64_t *dy, uint64_t *channel, uint64_t *depth)
{
    Jpeg2000DecoderContext *s = tile_work(job)->s;
    *dx = s->cdx[i];
    *dy = s->cdy[i];
    *channel = s->cdef[i];
    *depth = s->cbps[i];
    return true;
}

bool ff_vive_j2kd_write(uint64_t job, uint64_t i, uint64_t plane, uint64_t x, uint64_t y, uint64_t width,
                        uint64_t height, uint64_t step, uint64_t depth, uint64_t precision, uint64_t wide,
                        uint64_t floating)
{
    J2kTileWork *w = tile_work(job);
    ptrdiff_t pitch = w->frame->linesize[plane];
    size_t bytes = wide ? 2 : 1;
    const uint8_t *src = plane_data(&w->tile->comp[i], floating);
    uint8_t *dst = w->frame->data[plane] + (ptrdiff_t)y * pitch + (ptrdiff_t)(x * bytes);
    VivePlaneSpan span = vive_plane_span(height, pitch, ((width-1) * step + 1) * bytes);
    return vive_j2kd_pixels(src, width*height*4, dst+span.low, span.len, -span.low, pitch,
                            width, height, step*bytes, depth, precision, wide, floating, HAVE_BIGENDIAN);
}

static int jpeg2000_decode_tile(AVCodecContext *avctx, void *frame, int index, int thread)
{
    J2kTileWork w;
    uint64_t rc;
    w.s = avctx->priv_data;
    w.tile = &w.s->tile[index];
    w.frame = frame;
    return vive_j2kd_tile((uintptr_t)&w, w.s->ncomponents, w.tile->codsty[0].mct, AVERROR_PATCHWELCOME, &rc)
           ? (int)rc : AVERROR_INVALIDDATA;
}

bool ff_vive_j2kd_execute(uint64_t ctx, uint64_t frame, uint64_t tiles, uint64_t lossless, uint64_t *consumed)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    AVFrame *picture = frame_ref(frame);
    if (lossless) picture->flags |= AV_FRAME_FLAG_LOSSLESS;
    s->avctx->execute2(s->avctx, jpeg2000_decode_tile, picture, NULL, tiles);
    *consumed = bytestream2_tell(&s->g);
    return true;
}

bool ff_vive_j2kd_publish(uint64_t ctx, uint64_t frame)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    if (s->avctx->pix_fmt == AV_PIX_FMT_PAL8)
        memcpy(frame_ref(frame)->data[1], s->palette, AVPALETTE_SIZE);
    return true;
}

bool ff_vive_j2kd_free_component(uint64_t ctx, uint64_t tile, uint64_t i)
{
    Jpeg2000Tile *t = &decoder(ctx)->tile[tile];
    ff_jpeg2000_cleanup(&t->comp[i], &t->codsty[i]);
    return true;
}

bool ff_vive_j2kd_free_tile(uint64_t ctx, uint64_t tile)
{
    Jpeg2000Tile *t = &decoder(ctx)->tile[tile];
    av_freep(&t->comp);
    av_freep(&t->packed_headers);
    return true;
}

bool ff_vive_j2kd_free_packet(uint64_t ctx)
{
    Jpeg2000DecoderContext *s = decoder(ctx);
    av_freep(&s->packed_headers);
    s->packed_headers_size = 0;
    s->packed_headers_stream = (GetByteContext){0};
    av_freep(&s->tile);
    memset(s->codsty, 0, sizeof(s->codsty));
    memset(s->qntsty, 0, sizeof(s->qntsty));
    memset(s->properties, 0, sizeof(s->properties));
    memset(&s->poc, 0, sizeof(s->poc));
    s->numXtiles = s->numYtiles = s->ncomponents = 0;
    return true;
}

static av_cold int jpeg2000_decode_init(AVCodecContext *avctx)
{
    Jpeg2000DecoderContext *s = avctx->priv_data;
    uint64_t rc, factor;
    if (avctx->lowres)
        av_log(avctx, AV_LOG_WARNING, "lowres is overridden by reduction_factor but set anyway\n");
    av_assert0(vive_j2kd_init(avctx->lowres, s->reduction_factor, JPEG2000_MAX_RESLEVELS, AVERROR(EINVAL), &rc, &factor));
    s->reduction_factor = factor;
    if (rc) return rc;
    ff_jpeg2000dsp_init(&s->dsp);
    ff_jpeg2000_init_tier1_luts();
    return 0;
}

static int jpeg2000_decode_frame(AVCodecContext *avctx, AVFrame *f, int *got, AVPacket *pkt)
{
    Jpeg2000DecoderContext *s = avctx->priv_data;
    uint64_t rc, ready;
    s->avctx = avctx;
    bytestream2_init(&s->g, pkt->data, pkt->size);
    s->curtileno = -1;
    memset(s->cdef, -1, sizeof(s->cdef));
    av_assert0(vive_j2kd_frame((uintptr_t)s, (uintptr_t)f, pkt->data, pkt->size,
                              avctx->strict_std_compliance >= FF_COMPLIANCE_STRICT, avctx->skip_frame >= AVDISCARD_ALL,
                              AVERROR_INVALIDDATA, AVERROR(ENOMEM), &rc, &ready));
    *got = ready;
    return rc;
}
