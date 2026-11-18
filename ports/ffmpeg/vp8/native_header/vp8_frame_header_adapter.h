/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp8_native_header_vive.h"
#include "native_cursor.h"

static int vive_vp8_read_tag(VP8Context *s, const uint8_t **buf, int *size,
                             int *header_size, int *width, int *height)
{
    uint64_t fields, detail;
    unsigned start;
    if (!vive_vp8_native_frame_tag(*buf, *size, &fields, &detail))
        return AVERROR_INVALIDDATA;
    if ((fields & 3) == 1) {
        av_log(s->avctx, AV_LOG_ERROR, "Insufficient data (%d) for header\n", *size);
        return AVERROR_INVALIDDATA;
    }
    s->keyframe = (fields >> 2) & 1;
    s->invisible = (fields >> 3) & 1;
    s->profile = (fields >> 4) & 7;
    *header_size = s->header_partition_size = detail & 0x7ffff;
    if (fields & 128)
        av_log(s->avctx, AV_LOG_WARNING, "Unknown profile %d\n", s->profile);
    memcpy(s->put_pixels_tab, fields & 256 ? s->vp8dsp.put_vp8_bilinear_pixels_tab
                                         : s->vp8dsp.put_vp8_epel_pixels_tab, sizeof(s->put_pixels_tab));
    if ((fields & 3) == 2) {
        av_log(s->avctx, AV_LOG_ERROR, "Header size larger than data provided\n");
        return AVERROR_INVALIDDATA;
    }
    if ((fields & 3) == 3) {
        av_log(s->avctx, AV_LOG_ERROR, "Invalid start code 0x%x\n", (unsigned)(detail >> 24));
        return AVERROR_INVALIDDATA;
    }
    if (s->keyframe) {
        *width = (fields >> 16) & 0x3fff;
        *height = (fields >> 32) & 0x3fff;
        if ((fields >> 9) & 15)
            avpriv_request_sample(s->avctx, "Upscaling");
    }
    start = (detail >> 20) & 15;
    *buf += start;
    *size -= start;
    return 0;
}

static int vive_vp8_start_header(VP8Context *s, const uint8_t *buf, int size)
{
    uint64_t range, progress;
    if (!vive_vp8_native_header_start(buf, (size_t)size + 2, size, s->keyframe, s->c.code_word, &range, &progress))
        return AVERROR_INVALIDDATA;
    s->c.buffer = buf;
    s->c.end = buf + size;
    s->c.end_reached = 0;
    vive_vp8_cursor(&s->c, range, progress, 3);
    if (progress & 1024)
        return AVERROR_INVALIDDATA;
    if (s->keyframe) {
        s->colorspace = (progress >> 8) & 1;
        s->fullrange = (progress >> 9) & 1;
        if (s->colorspace)
            av_log(s->avctx, AV_LOG_WARNING, "Unspecified colorspace\n");
    }
    return 0;
}

static int vive_vp8_finish_header(VP8Context *s)
{
    VPXRangeCoder *c = &s->c;
    uint64_t range, progress, hardware;
    if (!vive_vp8_native_header_finish(c->buffer, vive_vp8_span(c), c->high, (int64_t)c->bits + 16,
                                       c->code_word, &range, &progress, &hardware))
        return AVERROR_INVALIDDATA;
    vive_vp8_cursor(c, range, progress, 0);
    s->coder_state_at_header_end.input = c->buffer + (int32_t)(hardware >> 32);
    s->coder_state_at_header_end.range = c->high;
    s->coder_state_at_header_end.value = hardware & 0xffff;
    s->coder_state_at_header_end.bit_count = (int8_t)(hardware >> 16);
    return 0;
}
