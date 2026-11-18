/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP3/Theora, Copyright (C) 2003-2004 the FFmpeg project, 2019 Peter Ross. */
#include "theora_adapter.h"

static inline Vp3DecodeContext *vive_theora_context(uint64_t ctx)
{
    return ((AVCodecContext *)(uintptr_t)ctx)->priv_data;
}

bool ff_theora_start(uint64_t ctx, uint64_t version)
{
    Vp3DecodeContext *s = vive_theora_context(ctx);
    s->theora_header = 0;
    s->theora = version;
    av_log((AVCodecContext *)(uintptr_t)ctx, AV_LOG_DEBUG, "Theora bitstream version %X\n", s->theora);
    return true;
}

bool ff_theora_zero(uint64_t ctx)
{
    Vp3DecodeContext *s = vive_theora_context(ctx);
    s->theora = 1;
    avpriv_request_sample(s->avctx, "theora 0");
    return true;
}

bool ff_theora_flip(uint64_t ctx)
{
    Vp3DecodeContext *s = vive_theora_context(ctx);
    s->flipped_image = 1;
    av_log((AVCodecContext *)(uintptr_t)ctx, AV_LOG_DEBUG, "Old (<alpha3) Theora bitstream, flipped image\n");
    return true;
}

bool ff_theora_coded(uint64_t ctx, uint64_t width, uint64_t height)
{
    Vp3DecodeContext *s = vive_theora_context(ctx);
    s->width = width; s->height = height;
    return true;
}

bool ff_theora_image_size(uint64_t ctx, uint64_t width, uint64_t height, uint64_t *status)
{
    *status = (int64_t)av_image_check_size(width, height, 0, ((AVCodecContext *)(uintptr_t)ctx));
    return true;
}

bool ff_theora_bad_geometry(uint64_t ctx, uint64_t width, uint64_t height, uint64_t x, uint64_t y,
                            uint64_t coded_w, uint64_t coded_h)
{
    av_log(((AVCodecContext *)(uintptr_t)ctx), AV_LOG_ERROR,
           "Invalid frame dimensions - w:%d h:%d x:%d y:%d (%dx%d).\n",
           (int)width, (int)height, (int)x, (int)y, (int)coded_w, (int)coded_h);
    return true;
}

bool ff_theora_bad_rate(uint64_t ctx)
{
    av_log(((AVCodecContext *)(uintptr_t)ctx), AV_LOG_ERROR, "Invalid framerate\n");
    return true;
}

bool ff_theora_frame_rate(uint64_t ctx, uint64_t num, uint64_t den)
{
    AVCodecContext *c = ((AVCodecContext *)(uintptr_t)ctx);
    av_reduce(&c->framerate.den, &c->framerate.num, den, num, 1 << 30);
    return true;
}

bool ff_theora_aspect(uint64_t ctx, uint64_t num, uint64_t den)
{
    AVCodecContext *c = ((AVCodecContext *)(uintptr_t)ctx);
    av_reduce(&c->sample_aspect_ratio.num, &c->sample_aspect_ratio.den, num, den, 1 << 30);
    ff_set_sar(c, c->sample_aspect_ratio);
    return true;
}

bool ff_theora_pixel_format(uint64_t ctx, uint64_t format)
{
    ((AVCodecContext *)(uintptr_t)ctx)->pix_fmt = theora_pix_fmts[format];
    return true;
}

bool ff_theora_bad_format(uint64_t ctx)
{
    av_log(((AVCodecContext *)(uintptr_t)ctx), AV_LOG_ERROR, "Invalid pixel format\n");
    return true;
}

bool ff_theora_dimensions(uint64_t ctx, uint64_t width, uint64_t height, uint64_t *status)
{
    *status = (int64_t)ff_set_dimensions(((AVCodecContext *)(uintptr_t)ctx), width, height);
    return true;
}

bool ff_theora_crop(uint64_t ctx, uint64_t width, uint64_t height, uint64_t x, uint64_t y)
{
    Vp3DecodeContext *s = vive_theora_context(ctx);
    AVCodecContext *c = (void *)(uintptr_t)ctx;
    c->width = width; c->height = height;
    s->offset_x = x; s->offset_y = y;
    return true;
}

bool ff_theora_color(uint64_t ctx, uint64_t system)
{
    AVCodecContext *c = ((AVCodecContext *)(uintptr_t)ctx);
    c->color_primaries = system == 1 ? AVCOL_PRI_BT470M : AVCOL_PRI_BT470BG;
    c->colorspace = AVCOL_SPC_BT470BG;
    c->color_trc = AVCOL_TRC_BT709;
    return true;
}

bool ff_theora_header_ready(uint64_t ctx)
{
    vive_theora_context(ctx)->theora_header = 1;
    return true;
}

bool ff_theora_setup_error(uint64_t ctx, uint64_t reason, uint64_t detail)
{
    AVCodecContext *c = ((AVCodecContext *)(uintptr_t)ctx);
    switch (reason) {
    case 0: av_log(c, AV_LOG_ERROR, "invalid number of base matrixes\n"); break;
    case 1: av_log(c, AV_LOG_ERROR, "invalid base matrix index\n"); break;
    case 2: av_log(c, AV_LOG_ERROR, "invalid qi %d > 63\n", (int)detail); break;
    case 3: av_log(c, AV_LOG_ERROR, "huffman tree overflow\n"); break;
    }
    return true;
}

bool ff_theora_tables_ready(uint64_t ctx)
{
    vive_theora_context(ctx)->theora_tables = 1;
    return true;
}

static int theora_decode_header(AVCodecContext *c, GetBitContext *gb)
{
    const int start = get_bits_count(gb);
    uint64_t status, next;
    const int ok = vive_theora_identification((uintptr_t)c, gb->buffer, (gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE,
                                              start, gb->size_in_bits, !!(c->flags2 & AV_CODEC_FLAG2_IGNORE_CROP),
                                              AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, &status, &next);
    if (!ok) return AVERROR_BUG;
    skip_bits_long(gb, (int)next - start);
    return (int)(int64_t)status;
}

#define THEORA_VIEW(member) (uint8_t *)(member), sizeof(member)
static int theora_decode_tables(AVCodecContext *c, GetBitContext *gb)
{
    Vp3DecodeContext *s = c->priv_data;
    const int start = get_bits_count(gb);
    uint64_t status, next;
    const int ok = vive_theora_setup((uintptr_t)c, gb->buffer, (gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE,
                                     start, gb->size_in_bits, s->theora, s->theora_header,
                                     THEORA_VIEW(s->filter_limit_values), THEORA_VIEW(s->coded_ac_scale_factor),
                                     THEORA_VIEW(s->coded_dc_scale_factor), THEORA_VIEW(s->base_matrix),
                                     THEORA_VIEW(s->qr_count), THEORA_VIEW(s->qr_size), THEORA_VIEW(s->qr_base),
                                     THEORA_VIEW(s->huffman_table), sizeof(HuffTable), offsetof(HuffTable, nb_entries),
                                     HAVE_BIGENDIAN, AVERROR_INVALIDDATA, &status, &next);
    if (!ok) return AVERROR_BUG;
    skip_bits_long(gb, (int)next - start);
    return (int)(int64_t)status;
}
#undef THEORA_VIEW

typedef struct {
    AVCodecContext *avctx;
    const uint8_t *headers[3];
    int lengths[3];
    GetBitContext bits;
} TheoraOpen;

static inline TheoraOpen *theora_job(uint64_t job) { return (void *)(uintptr_t)job; }

bool ff_theora_open_reset(uint64_t job)
{
    AVCodecContext *c = theora_job(job)->avctx;
    c->pix_fmt = AV_PIX_FMT_YUV420P;
    ((Vp3DecodeContext *)c->priv_data)->theora = 1;
    return true;
}

bool ff_theora_split(uint64_t job, uint64_t expected, uint64_t *status)
{
    TheoraOpen *j = theora_job(job);
    *status = (int64_t)avpriv_split_xiph_headers(j->avctx->extradata, j->avctx->extradata_size,
                                                expected, j->headers, j->lengths);
    return true;
}

bool ff_theora_part_size(uint64_t job, uint64_t index, uint64_t *size)
{
    *size = theora_job(job)->lengths[index];
    return true;
}

bool ff_theora_part(uint64_t job, uint64_t index, uint64_t skip, uint64_t *tag, uint64_t *status)
{
    TheoraOpen *j = theora_job(job);
    int ret = init_get_bits8(&j->bits, j->headers[index], j->lengths[index]);
    *status = (int64_t)ret;
    *tag = 0;
    if (ret >= 0) {
        *tag = j->headers[index][0];
        skip_bits_long(&j->bits, skip);
    }
    return true;
}

bool ff_theora_parse_part(uint64_t job, uint64_t setup, uint64_t *status)
{
    TheoraOpen *j = theora_job(job);
    int code = setup ? theora_decode_tables(j->avctx, &j->bits) : theora_decode_header(j->avctx, &j->bits);
    *status = (int64_t)code;
    return true;
}

bool ff_theora_remaining(uint64_t job, uint64_t *bits)
{
    *bits = (int64_t)get_bits_left(&theora_job(job)->bits);
    return true;
}

bool ff_theora_version(uint64_t job, uint64_t *version)
{
    *version = ((Vp3DecodeContext *)theora_job(job)->avctx->priv_data)->theora;
    return true;
}

bool ff_theora_open_decoder(uint64_t job, uint64_t *status)
{
    *status = (int64_t)vp3_decode_init(theora_job(job)->avctx);
    return true;
}

bool ff_theora_open_error(uint64_t job, uint64_t reason, uint64_t detail, uint64_t packet)
{
    AVCodecContext *c = theora_job(job)->avctx;
    switch (reason) {
    case 0: av_log(c, AV_LOG_ERROR, "Missing extradata!\n"); break;
    case 1: av_log(c, AV_LOG_ERROR, "Corrupt extradata\n"); break;
    case 2: av_log(c, AV_LOG_ERROR, "Invalid extradata!\n"); break;
    case 3: av_log(c, AV_LOG_ERROR, "Unknown Theora config packet: %d\n", (int)detail); break;
    case 4: av_log(c, AV_LOG_WARNING, "%d bits left in packet %X\n", (int)detail, (unsigned)packet); break;
    }
    return true;
}

static av_cold int theora_decode_init(AVCodecContext *c)
{
    TheoraOpen j = { .avctx = c };
    uint64_t status;
    return vive_theora_open((uintptr_t)&j, c->extradata_size, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
