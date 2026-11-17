/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VIVE_XPM_DECODE_BODY
#include "xpm_decoder_planes.h"
#include <limits.h>

typedef struct {
    AVCodecContext *ctx;
    AVFrame *frame;
    AVPacket *packet;
    XPMDecContext *xpm;
    int *got;
    size_t palette_span;
} XpmDecode;

static inline bool xpm_error(int ret, uint64_t *error)
{
    if (ret >= 0) return true;
    *error = (int64_t)ret;
    return false;
}

static inline bool ff_xpm_snapshot(uint64_t job, uint64_t *error)
{
    XpmDecode *s = (void *)(uintptr_t)job;
    XPMDecContext *x = s->xpm;
    av_fast_padded_malloc(&x->buf, &x->buf_size, s->packet->size);
    if (!x->buf) return xpm_error(AVERROR(ENOMEM), error);
    if (!vive_xpm_snapshot(s->packet->data, s->packet->size, x->buf, (size_t)s->packet->size + 1))
        return xpm_error(AVERROR_INVALIDDATA, error);
    return true;
}

static inline bool ff_xpm_parameters(uint64_t job, uint64_t limit, uint64_t *status, uint64_t *w,
                                     uint64_t *h, uint64_t *colors, uint64_t *cpp, uint64_t *after)
{
    XpmDecode *s = (void *)(uintptr_t)job;
    return vive_xpm_parameters(s->xpm->buf, s->packet->size, limit, status, w, h, colors, cpp, after);
}

static inline bool ff_xpm_dimensions(uint64_t job, uint64_t w, uint64_t h, uint64_t *error)
{
    XpmDecode *s = (void *)(uintptr_t)job;
    return xpm_error(ff_set_dimensions(s->ctx, (int32_t)w, (int32_t)h), error);
}

static inline bool ff_xpm_log(uint64_t job, uint64_t kind, uint64_t value)
{
    static const char *const messages[] = {
        "missing signature\n", "missing image parameters\n",
        "unsupported/invalid number of chars per pixel: %d\n", "invalid number of colors: %d\n",
    };
    XpmDecode *s = (void *)(uintptr_t)job;
    av_log(s->ctx, AV_LOG_ERROR, messages[kind - 1], (int32_t)value);
    return true;
}

static inline bool ff_xpm_get_frame(uint64_t job, uint64_t *error)
{
    XpmDecode *s = (void *)(uintptr_t)job;
    return xpm_error(ff_get_buffer(s->ctx, s->frame, 0), error);
}

static inline bool ff_xpm_get_palette(uint64_t job, uint64_t bytes, uint64_t *error)
{
    XpmDecode *s = (void *)(uintptr_t)job;
    av_fast_padded_malloc(&s->xpm->pixels, &s->xpm->pixels_size, bytes);
    s->palette_span = bytes;
    return s->xpm->pixels != NULL || xpm_error(AVERROR(ENOMEM), error);
}

static inline bool ff_xpm_output(uint64_t job, uint64_t width, uint64_t h)
{
    XpmDecode *s = (void *)(uintptr_t)job;
    uint64_t low, step;
    size_t available = ff_vive_packet_available(s->packet);
    return ff_vive_bind_decoder_plane(s->frame, 0, s->packet,
               ff_vive_decoder_packet_readable(s->packet, available), width, h, vive_xpm_writable, &low, &step) >= 0
           && (h == 1 || width <= step);
}

static inline bool ff_xpm_read_palette(uint64_t job, uint64_t at, uint64_t colors, uint64_t cpp, uint64_t *after)
{
    XpmDecode *s = (void *)(uintptr_t)job;
    return vive_xpm_read_palette(s->xpm->buf, s->packet->size, (uint8_t *)s->xpm->pixels, s->palette_span,
                                 at, colors, cpp, HAVE_BIGENDIAN, after);
}

static inline bool ff_xpm_read_row(uint64_t job, uint64_t y, uint64_t width, uint64_t at, uint64_t cpp,
                                   uint64_t *after)
{
    XpmDecode *s = (void *)(uintptr_t)job;
    return vive_xpm_read_row(s->xpm->buf, s->packet->size, (const uint8_t *)s->xpm->pixels, s->palette_span,
                             s->frame->data[0] + (ptrdiff_t)y * s->frame->linesize[0], width, at, cpp, after);
}

static inline bool ff_xpm_discard_frame(uint64_t job)
{
    av_frame_unref(((XpmDecode *)(uintptr_t)job)->frame);
    return true;
}

static inline bool ff_xpm_publish_frame(uint64_t job)
{
    *((XpmDecode *)(uintptr_t)job)->got = 1;
    return true;
}

static inline bool ff_xpm_free_palette(uint64_t job)
{
    av_freep(&((XPMDecContext *)(uintptr_t)job)->pixels);
    return true;
}

static inline bool ff_xpm_free_text(uint64_t job)
{
    XPMDecContext *x = (void *)(uintptr_t)job;
    av_freep(&x->buf);
    x->buf_size = 0;
    return true;
}

static int xpm_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *packet)
{
    XpmDecode s = { ctx, frame, packet, ctx->priv_data, got };
    uint64_t code;
    ctx->pix_fmt = AV_PIX_FMT_BGRA;
    if ((size_t)packet->size > ff_vive_packet_available(packet))
        return AVERROR_INVALIDDATA;
    return vive_xpm_decode_frame((uintptr_t)&s, packet->size, ULONG_MAX, SIZE_MAX, ctx->skip_frame >= AVDISCARD_ALL,
                                 AVERROR_INVALIDDATA, AVERROR(ENOMEM), &code) ? (int)(int64_t)code : AVERROR_BUG;
}

static av_cold int xpm_decode_close(AVCodecContext *ctx)
{
    return vive_xpm_close((uintptr_t)ctx->priv_data) ? 0 : AVERROR_BUG;
}
