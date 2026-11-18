/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_frame.h"
#include "vive_ff_bitstream_state.h"

static void vp9_read_frame_parameters(AVCodecContext *avctx, const uint8_t *data, int size)
{
    VP9Context *s = avctx->priv_data;
    VP9BitstreamHeader *h = &s->s.h;
    uint8_t state[24];
    vive_ff_load_bits(state, &s->gb);
#define FEATURE_OFFSET(field) (offsetof(VP9BitstreamHeader, segmentation.feat[0].field) - \
                               offsetof(VP9BitstreamHeader, segmentation.feat[0]))
    av_assert0(vive_vp9_frame_parameters(data, (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE,
               (const uint8_t *)ff_vp9_dc_qlookup[s->bpp_index], sizeof(ff_vp9_dc_qlookup[0]),
               (const uint8_t *)ff_vp9_ac_qlookup[s->bpp_index], sizeof(ff_vp9_ac_qlookup[0]),
               state, sizeof(state), (uint8_t *)&h->filter, sizeof(h->filter), (uint8_t *)&h->lf_delta, sizeof(h->lf_delta),
               &h->yac_qi, offsetof(VP9BitstreamHeader, lossless) - offsetof(VP9BitstreamHeader, yac_qi) + 1,
               (uint8_t *)&h->segmentation, offsetof(VP9BitstreamHeader, segmentation.feat) -
                                             offsetof(VP9BitstreamHeader, segmentation),
               (uint8_t *)h->segmentation.feat, sizeof(h->segmentation.feat),
               s->filter_lut.lim_lut, sizeof(s->filter_lut.lim_lut),
               s->filter_lut.mblim_lut, sizeof(s->filter_lut.mblim_lut),
               h->keyframe || h->errorres || h->intraonly, HAVE_BIGENDIAN,
               FEATURE_OFFSET(q_val), FEATURE_OFFSET(lf_val), FEATURE_OFFSET(qmul), FEATURE_OFFSET(lflvl)));
#undef FEATURE_OFFSET
    vive_ff_store_bits(&s->gb, state);
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
    if (h->lossless)
        avctx->properties |= FF_CODEC_PROPERTY_LOSSLESS;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
}

static int vp9_read_frame_geometry(AVCodecContext *avctx, const uint8_t *data, int size,
                                   int *ref, int *width, int *height, int *context)
{
    VP9Context *s = avctx->priv_data;
    VP9BitstreamHeader *h = &s->s.h;
    uint32_t frames[9][3];
    uint8_t state[24], color[6];
    uint64_t w, ht, ctx, action, index, mode, profile, last;
    for (int i = 0; i < 9; ++i) {
        const AVFrame *f = i < 8 ? s->s.refs[i].f : s->s.frames[CUR_FRAME].tf.f;
        frames[i][0] = !!f;
        frames[i][1] = f ? f->width : 0;
        frames[i][2] = f ? f->height : 0;
    }
    vive_ff_load_bits(state, &s->gb);
    av_assert0(vive_vp9_frame_prefix(data, (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE,
               (const uint8_t *)frames, sizeof(frames), state, sizeof(state),
               &h->profile, offsetof(VP9BitstreamHeader, highprecisionmvs) - offsetof(VP9BitstreamHeader, profile) + 1,
               &h->allowcompinter, offsetof(VP9BitstreamHeader, varcompref) - offsetof(VP9BitstreamHeader, allowcompinter) +
                                   sizeof(h->varcompref), color, sizeof(color), HAVE_BIGENDIAN,
               h->filtermode, avctx->profile, s->last_keyframe,
               &w, &ht, &ctx, &action, &index, &mode, &profile, &last));
    vive_ff_store_bits(&s->gb, state);
    s->last_keyframe = last;
    h->filtermode = mode;
    avctx->profile = profile;
    if (color[0]) {
        static const enum AVColorSpace spaces[] = {
            AVCOL_SPC_UNSPECIFIED, AVCOL_SPC_BT470BG, AVCOL_SPC_BT709, AVCOL_SPC_SMPTE170M,
            AVCOL_SPC_SMPTE240M, AVCOL_SPC_BT2020_NCL, AVCOL_SPC_RESERVED, AVCOL_SPC_RGB,
        };
        static const enum AVPixelFormat formats[][5] = {
            { AV_PIX_FMT_YUV444P,   AV_PIX_FMT_YUV422P,   AV_PIX_FMT_YUV440P,   AV_PIX_FMT_YUV420P,   AV_PIX_FMT_GBRP   },
            { AV_PIX_FMT_YUV444P10, AV_PIX_FMT_YUV422P10, AV_PIX_FMT_YUV440P10, AV_PIX_FMT_YUV420P10, AV_PIX_FMT_GBRP10 },
            { AV_PIX_FMT_YUV444P12, AV_PIX_FMT_YUV422P12, AV_PIX_FMT_YUV440P12, AV_PIX_FMT_YUV420P12, AV_PIX_FMT_GBRP12 },
        };
        s->bpp_index = color[1];
        s->bytesperpixel = 1 + (color[1] != 0);
        avctx->colorspace = spaces[color[2]];
        avctx->color_range = color[3] ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
        s->ss_h = color[4];
        s->ss_v = color[5];
        s->pix_fmt = formats[color[1]][color[2] == 7 ? 4 : 2 * s->ss_v + s->ss_h];
    }
    switch (action) {
    case 0: *width = w; *height = ht; *context = ctx; return 1;
    case 1: *ref = index; return 0;
    case 2: av_log(avctx, AV_LOG_ERROR, "Invalid frame marker\n"); break;
    case 3: av_log(avctx, AV_LOG_ERROR, "Profile %d is not yet supported\n", avctx->profile); break;
    case 4: av_log(avctx, AV_LOG_ERROR, "Invalid sync code\n"); break;
    case 5: av_log(avctx, AV_LOG_ERROR, "Reserved bit set in RGB\n"); break;
    case 6: av_log(avctx, AV_LOG_ERROR, "RGB not supported in profile %d\n", avctx->profile); break;
    case 7: av_log(avctx, AV_LOG_ERROR, "YUV 4:2:0 not supported in profile %d\n", avctx->profile); break;
    case 8: av_log(avctx, AV_LOG_ERROR, "Profile %d color details reserved bit set\n", avctx->profile); break;
    case 9: av_log(avctx, AV_LOG_ERROR, "Not all references are available\n"); break;
    }
    return AVERROR_INVALIDDATA;
}

static unsigned vp9_read_tile_layout(AVCodecContext *avctx, const uint8_t *data, int size,
                                     int changed, int *workers, int *range_coders)
{
    VP9Context *s = avctx->priv_data;
    uint8_t state[24];
    uint64_t col_log, row_log, cols, rows, rebuild, active, coders;
    vive_ff_load_bits(state, &s->gb);
    av_assert0(vive_vp9_tile_geometry(data, (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE,
               state, sizeof(state), s->sb_cols, s->s.h.tiling.tile_cols, changed,
               avctx->active_thread_type == FF_THREAD_SLICE, &col_log, &row_log,
               &cols, &rows, &rebuild, &active, &coders));
    vive_ff_store_bits(&s->gb, state);
    s->s.h.tiling.log2_tile_cols = col_log;
    s->s.h.tiling.log2_tile_rows = row_log;
    s->s.h.tiling.tile_rows = rows;
    *workers = active;
    *range_coders = coders;
    return rebuild ? cols : 0;
}

static int vp9_set_reference_scales(AVCodecContext *avctx, int width, int height)
{
    VP9Context *s = avctx->priv_data;
    uint32_t refs[3][3];
    uint64_t warnings, bad, valid;
    for (unsigned i = 0; i < 3; ++i) {
        const AVFrame *f = s->s.refs[s->s.h.refidx[i]].f;
        refs[i][0] = f->width;
        refs[i][1] = f->height;
        refs[i][2] = f->format;
    }
    av_assert0(vive_vp9_reference_scales((const uint8_t *)refs, sizeof(refs),
               (uint8_t *)s->mvscale, sizeof(s->mvscale), (uint8_t *)s->mvstep, sizeof(s->mvstep),
               width, height, (uint32_t)avctx->pix_fmt, HAVE_BIGENDIAN, &warnings, &bad, &valid));
    for (unsigned i = 0; i < 3; ++i)
        if (warnings & (1 << i))
            av_log(avctx, AV_LOG_WARNING, "Invalid ref frame dimensions %dx%d for frame size %dx%d\n",
                   (int)refs[i][0], (int)refs[i][1], width, height);
    if (bad < 3) {
        av_log(avctx, AV_LOG_ERROR, "Ref pixfmt (%s) did not match current frame (%s)\n",
               av_get_pix_fmt_name(refs[bad][2]), av_get_pix_fmt_name(avctx->pix_fmt));
        return AVERROR_INVALIDDATA;
    }
    if (!valid) {
        av_log(avctx, AV_LOG_ERROR, "No valid reference frame is found, bitstream not supported\n");
        return AVERROR_INVALIDDATA;
    }
    return 0;
}

static void vp9_reset_probability_contexts(VP9Context *s, int context)
{
    av_assert0(vive_vp9_reset_contexts((uint8_t *)s->prob_ctx, sizeof(s->prob_ctx),
               (const uint8_t *)&ff_vp9_default_probs, sizeof(ff_vp9_default_probs),
               (const uint8_t *)ff_vp9_default_coef_probs, sizeof(ff_vp9_default_coef_probs),
               offsetof(VP9Context, prob_ctx[0].coef) - offsetof(VP9Context, prob_ctx),
               s->s.h.keyframe, s->s.h.intraonly, s->s.h.errorres, s->s.h.resetctx, context));
}

static int vp9_read_partition(AVCodecContext *avctx, const uint8_t *data, int size,
                              const uint8_t **partition, int *length)
{
    VP9Context *s = avctx->priv_data;
    uint8_t state[24];
    uint64_t bytes, header, offset, invalid;
    vive_ff_load_bits(state, &s->gb);
    av_assert0(vive_vp9_partition_bounds(data, (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE,
               state, sizeof(state), size, &bytes, &header, &offset, &invalid));
    vive_ff_store_bits(&s->gb, state);
    s->s.h.compressed_header_size = *length = bytes;
    s->s.h.uncompressed_header_size = header;
    if (invalid) {
        av_log(avctx, AV_LOG_ERROR, "Invalid compressed header size\n");
        return AVERROR_INVALIDDATA;
    }
    *partition = data + offset;
    return 0;
}

static void vp9_begin_tiles(VP9Context *s)
{
    av_assert0(vive_vp9_prepare_tiles((uint8_t *)s->td, s->active_tile_cols * sizeof(*s->td),
               s->active_tile_cols, sizeof(*s->td),
               offsetof(VP9TileData, counts), offsetof(VP9TileData, counts.coef),
               offsetof(VP9TileData, counts) + sizeof(s->td[0].counts),
               offsetof(VP9TileData, nb_block_structure), s->s.h.keyframe || s->s.h.intraonly, HAVE_BIGENDIAN));
}
