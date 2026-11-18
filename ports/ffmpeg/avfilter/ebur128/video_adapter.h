/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ebur128.h"
#include "libavutil/intfloat.h"

bool vebu_bad_size(uint64_t link, uint64_t w, uint64_t h)
{
    AVFilterLink *out = (AVFilterLink *)(uintptr_t)link;
    av_log(out->src, AV_LOG_ERROR, "Video size %dx%d is too small, minimum size is 640x480\n", (int)w, (int)h);
    return true;
}

static size_t ebu_picture_bytes(const AVFrame *p)
{
    return (size_t)(p->height - 1) * p->linesize[0] + (size_t)p->width * 3;
}

bool vebu_allocate_picture(uint64_t link, uint64_t w, uint64_t h, uint64_t fps, uint64_t rows, uint64_t *status)
{
    AVFilterLink *out = (AVFilterLink *)(uintptr_t)link;
    EBUR128Context *s = out->src->priv;
    AVFrame *p;
    out->w = w;
    out->h = h;
    out->sample_aspect_ratio = (AVRational){1, 1};
    ff_filter_link(out)->frame_rate = (AVRational){fps, 1};
    out->time_base = (AVRational){1, fps};
    av_frame_free(&s->outpicref);
    av_freep(&s->meter_rows);
    s->outpicref = p = ff_get_video_buffer(out, out->w, out->h);
    if (!p || !(s->meter_rows = av_calloc(rows, sizeof(*s->meter_rows)))) {
        *status = AVERROR(ENOMEM);
        return true;
    }
    p->sample_aspect_ratio = out->sample_aspect_ratio;
    *status = 0;
    return vive_ebu_video_background(p->data[0], ebu_picture_bytes(p), s->meter_rows, rows,
                                     avpriv_cga_font_get(), 256 * 8, p->linesize[0], w, h, s->meter);
}

static int config_video_output(AVFilterLink *out)
{
    EBUR128Context *s = out->src->priv;
    uint64_t code;
    return vive_ebu_video_config((uintptr_t)out, s->w, s->h, AVERROR(EINVAL), &code) ? (int)code : AVERROR_BUG;
}

bool vebu_format_caption(uint8_t *text, size_t size, uint64_t target, uint64_t relative, uint64_t m, uint64_t s,
                         uint64_t i, uint64_t range, uint64_t *count)
{
    const int length = snprintf((char *)text, size,
        "TARGET:%d LUFS    M:%6.1f S:%6.1f     I:%6.1f %s       LRA:%6.1f LU     ",
        (int32_t)target, av_int2double(m), av_int2double(s), av_int2double(i), relative ? "LU" : "LUFS",
        av_int2double(range));
    if (length < 0)
        return false;
    *count = FFMIN((size_t)length, size - 1);
    return true;
}

static int ebu_video_paint(AVFilterLink *out, uint64_t m, uint64_t st, uint64_t i, uint64_t range)
{
    EBUR128Context *s = out->src->priv;
    AVFrame *p = s->outpicref;
    uint8_t caption[128];
    return vive_ebu_video_render(p->data[0], ebu_picture_bytes(p), s->meter_rows, p->height,
                                 avpriv_vga16_font_get(), 256 * 16, caption, sizeof(caption), p->linesize[0],
                                 s->w, s->h, s->meter, s->target, s->gauge_type, s->scale, m, st, i, range)
               ? 0 : AVERROR_BUG;
}
