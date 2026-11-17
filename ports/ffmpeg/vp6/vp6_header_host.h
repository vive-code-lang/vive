/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct VP6HeaderInput {
    VP56Context *decoder;
    const uint8_t *packet;
} VP6HeaderInput;

static VP56Context *header_decoder(uint64_t ctx)
{
    return ((VP6HeaderInput *)(uintptr_t)ctx)->decoder;
}

bool ff_vp6_mark(uint64_t ctx, uint64_t keymask, uint64_t quant)
{
    VP56Context *s = header_decoder(ctx);
    AVFrame *frame = s->frames[VP56_FRAME_CURRENT];
    frame->flags = (frame->flags & ~AV_FRAME_FLAG_KEY) | keymask;
    ff_vp56_init_dequant(s, quant);
    return true;
}

bool ff_vp6_flavor(uint64_t ctx, uint64_t filter, uint64_t interlace, uint64_t table)
{
    VP56Context *s = header_decoder(ctx);
    s->filter_header = filter;
    s->interlaced = interlace;
    s->def_coeff_reorder = (const uint8_t *)(uintptr_t)table;
    return true;
}

bool ff_vp6_shape(uint64_t ctx, uint64_t *macroblocks, uint64_t *coded_w,
                  uint64_t *coded_h, uint64_t *width, uint64_t *height, uint64_t *extra)
{
    VP56Context *s = header_decoder(ctx);
    *macroblocks = !!s->macroblocks;
    *coded_w = s->avctx->coded_width;
    *coded_h = s->avctx->coded_height;
    *width = s->avctx->width;
    *height = s->avctx->height;
    *extra = s->avctx->extradata_size;
    return true;
}

bool ff_vp6_invalid_size(uint64_t ctx, uint64_t w, uint64_t h)
{
    av_log(header_decoder(ctx)->avctx, AV_LOG_ERROR, "Invalid size %dx%d\n", (int)w, (int)h);
    return true;
}

bool ff_vp6_set_coded(uint64_t ctx, uint64_t w, uint64_t h)
{
    AVCodecContext *avctx = header_decoder(ctx)->avctx;
    avctx->coded_width = w;
    avctx->coded_height = h;
    return true;
}

bool ff_vp6_dimensions(uint64_t ctx, uint64_t w, uint64_t h, uint64_t *result)
{
    *result = ff_set_dimensions(header_decoder(ctx)->avctx, w, h);
    return true;
}

bool ff_vp6_cropping(uint64_t ctx, uint64_t *crop, uint64_t *width, uint64_t *height)
{
    AVCodecContext *avctx = header_decoder(ctx)->avctx;
    *crop = avctx->extradata[0];
    *width = avctx->width;
    *height = avctx->height;
    return true;
}

bool ff_vp6_set_display(uint64_t ctx, uint64_t w, uint64_t h)
{
    AVCodecContext *avctx = header_decoder(ctx)->avctx;
    avctx->width = (int)w;
    avctx->height = (int)h;
    return true;
}

bool ff_vp6_prior(uint64_t ctx, uint64_t *version, uint64_t *filter, uint64_t *w, uint64_t *h)
{
    VP56Context *s = header_decoder(ctx);
    *version = s->sub_version;
    *filter = s->filter_header;
    *w = s->avctx->coded_width;
    *h = s->avctx->coded_height;
    return true;
}

bool ff_vp6_main_range(uint64_t ctx, uint64_t offset, uint64_t size, uint64_t *result)
{
    VP6HeaderInput *in = (void *)(uintptr_t)ctx;
    *result = ff_vpx_init_range_decoder(&in->decoder->c, in->packet + offset, (int)size);
    return true;
}

bool ff_vp6_bits(uint64_t ctx, uint64_t count, uint64_t *value)
{
    *value = vp56_rac_gets(&header_decoder(ctx)->c, count);
    return true;
}

bool ff_vp6_key_state(uint64_t ctx, uint64_t version, uint64_t golden)
{
    VP56Context *s = header_decoder(ctx);
    s->sub_version = version;
    s->golden_frame = golden;
    return true;
}

bool ff_vp6_golden(uint64_t ctx, uint64_t value)
{
    header_decoder(ctx)->golden_frame = value;
    return true;
}

bool ff_vp6_deblock(uint64_t ctx, uint64_t value)
{
    header_decoder(ctx)->deblock_filtering = value;
    return true;
}

bool ff_vp6_mode(uint64_t ctx, uint64_t value)
{
    header_decoder(ctx)->filter_mode = value;
    return true;
}

bool ff_vp6_limits(uint64_t ctx, uint64_t variance, uint64_t vector)
{
    VP56Context *s = header_decoder(ctx);
    s->sample_variance_threshold = variance;
    s->max_vector_length = vector;
    return true;
}

bool ff_vp6_selection(uint64_t ctx, uint64_t value)
{
    header_decoder(ctx)->filter_selection = value;
    return true;
}

bool ff_vp6_default_coeff(uint64_t ctx, uint64_t huffman)
{
    VP56Context *s = header_decoder(ctx);
    s->use_huffman = huffman;
    s->parse_coeff = vp6_parse_coeff;
    return true;
}

bool ff_vp6_huffman_bits(uint64_t ctx, uint64_t offset, uint64_t size, uint64_t *result)
{
    VP6HeaderInput *in = (void *)(uintptr_t)ctx;
    VP56Context *s = in->decoder;
    s->parse_coeff = vp6_parse_coeff_huffman;
    *result = init_get_bits8(&s->gb, in->packet + offset, size);
    return true;
}

bool ff_vp6_coeff_range(uint64_t ctx, uint64_t offset, uint64_t size, uint64_t *result)
{
    VP6HeaderInput *in = (void *)(uintptr_t)ctx;
    *result = ff_vpx_init_range_decoder(&in->decoder->cc, in->packet + offset, size);
    return true;
}

bool ff_vp6_select_range(uint64_t ctx, uint64_t secondary)
{
    VP56Context *s = header_decoder(ctx);
    s->ccp = secondary ? &s->cc : &s->c;
    return true;
}
