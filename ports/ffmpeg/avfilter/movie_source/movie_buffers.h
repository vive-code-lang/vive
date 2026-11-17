/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MOVIE_BUFFERS_H
#define VIVE_MOVIE_BUFFERS_H
#include "movie_buffers_api.h"

typedef struct ViveMovieBuffer {
    AVCodecContext *decoder;
    AVFilterLink *out;
    AVFrame *frame;
    int flags;
} ViveMovieBuffer;
static inline ViveMovieBuffer *vmb_request(uint64_t h)
{
    return (ViveMovieBuffer *)(uintptr_t)h;
}
bool vmb_layout_differs(uint64_t h, uint64_t *different)
{
    ViveMovieBuffer *b = vmb_request(h);
    *different = av_channel_layout_compare(&b->out->ch_layout, &b->frame->ch_layout);
    return true;
}
bool vmb_codec_buffer(uint64_t h, uint64_t *status)
{
    ViveMovieBuffer *b = vmb_request(h);
    *status = avcodec_default_get_buffer2(b->decoder, b->frame, b->flags);
    return true;
}
bool vmb_align_dimensions(uint64_t h, uint64_t width, uint64_t height,
                          uint64_t *aligned_width, uint64_t *aligned_height)
{
    int w = width, hgt = height, linesize_align[AV_NUM_DATA_POINTERS];
    avcodec_align_dimensions2(vmb_request(h)->decoder, &w, &hgt, linesize_align);
    *aligned_width = w;
    *aligned_height = hgt;
    return true;
}
bool vmb_video_buffer(uint64_t h, uint64_t w, uint64_t height, uint64_t *raw)
{
    AVFrame *f = ff_default_get_video_buffer(vmb_request(h)->out, w, height);
    *raw = (uintptr_t)f;
    return f != NULL;
}
bool vmb_audio_buffer(uint64_t h, uint64_t samples, uint64_t *raw)
{
    AVFrame *f = ff_default_get_audio_buffer(vmb_request(h)->out, samples);
    *raw = (uintptr_t)f;
    return f != NULL;
}
bool vmb_copy_properties(uint64_t h, uint64_t raw)
{
    return av_frame_copy_props((AVFrame *)(uintptr_t)raw, vmb_request(h)->frame) >= 0;
}
bool vmb_unref_frame(uint64_t h)
{
    av_frame_unref(vmb_request(h)->frame);
    return true;
}
bool vmb_move_to_decoder(uint64_t h, uint64_t raw)
{
    av_frame_move_ref(vmb_request(h)->frame, (AVFrame *)(uintptr_t)raw);
    return true;
}
bool vmb_free_buffer(uint64_t raw)
{
    AVFrame *f = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&f);
    return true;
}
bool vmb_restore_dimensions(uint64_t h, uint64_t width, uint64_t height)
{
    AVFrame *f = vmb_request(h)->frame;
    f->width = width;
    f->height = height;
    return true;
}

static int get_buffer(AVCodecContext *avctx, AVFrame *frame, int flags)
{
    MovieStream *st = avctx->opaque;
    AVFilterLink *out = st->link;
    ViveMovieBuffer b = { avctx, out, frame, flags };
    uint64_t status;
    return vive_movie_get_buffer((uintptr_t)&b, avctx->codec_type,
               AVMEDIA_TYPE_VIDEO, AVMEDIA_TYPE_AUDIO, avctx->codec->capabilities, AV_CODEC_CAP_DR1,
               frame->format, out->format, frame->width, frame->height, out->w, out->h,
               frame->sample_rate, out->sample_rate, frame->nb_samples, AVERROR(ENOMEM),
               &status) ? (int)(int64_t)status : AVERROR_BUG;
}

typedef struct ViveMovieFormats {
    const MovieStream *streams;
    AVFilterFormatsConfig **out;
} ViveMovieFormats;
static inline ViveMovieFormats *vmb_formats(uint64_t h)
{
    return (ViveMovieFormats *)(uintptr_t)h;
}
bool vmb_stream_kind(uint64_t h, uint64_t i, uint64_t *type)
{
    *type = vmb_formats(h)->streams[i].st->codecpar->codec_type;
    return true;
}
#define VMB_FORMAT(name, member, target) \
bool vmb_##name(uint64_t h, uint64_t i, uint64_t *status) \
{ \
    ViveMovieFormats *q = vmb_formats(h); \
    const int values[] = { q->streams[i].st->codecpar->member, -1 }; \
    *status = ff_formats_ref(ff_make_format_list(values), &q->out[i]->target); \
    return true; \
}
VMB_FORMAT(format, format, formats)
VMB_FORMAT(color_space, color_space, color_spaces)
VMB_FORMAT(color_range, color_range, color_ranges)
VMB_FORMAT(sample_rate, sample_rate, samplerates)
#undef VMB_FORMAT
bool vmb_channel_layout(uint64_t h, uint64_t i, uint64_t *status)
{
    ViveMovieFormats *q = vmb_formats(h);
    AVChannelLayout values[] = { q->streams[i].st->codecpar->ch_layout, {0} };
    *status = ff_channel_layouts_ref(ff_make_channel_layout_list(values), &q->out[i]->channel_layouts);
    return true;
}
static int movie_query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **cfg_in,
                               AVFilterFormatsConfig **cfg_out)
{
    const MovieContext *movie = ctx->priv;
    ViveMovieFormats q = { movie->st, cfg_out };
    uint64_t status;
    return vive_movie_query_formats((uintptr_t)&q, ctx->nb_outputs, AVMEDIA_TYPE_VIDEO,
                                    AVMEDIA_TYPE_AUDIO, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

typedef struct ViveMovieOutput {
    MovieStream *stream;
    AVFilterLink *link;
} ViveMovieOutput;
static inline ViveMovieOutput *vmb_output(uint64_t h)
{
    return (ViveMovieOutput *)(uintptr_t)h;
}
bool vmb_time_base(uint64_t h)
{
    ViveMovieOutput *o = vmb_output(h);
    o->link->time_base = o->stream->st->time_base;
    return true;
}
bool vmb_video_props(uint64_t h)
{
    ViveMovieOutput *o = vmb_output(h);
    const AVStream *st = o->stream->st;
    o->link->w = st->codecpar->width;
    o->link->h = st->codecpar->height;
    ff_filter_link(o->link)->frame_rate = st->r_frame_rate;
    return true;
}
bool vmb_bind_link(uint64_t h)
{
    ViveMovieOutput *o = vmb_output(h);
    o->stream->link = o->link;
    return true;
}
static int movie_config_output_props(AVFilterLink *outlink)
{
    MovieContext *movie = outlink->src->priv;
    MovieStream *st = &movie->st[FF_OUTLINK_IDX(outlink)];
    ViveMovieOutput o = { st, outlink };
    uint64_t status;
    return vive_movie_output_props((uintptr_t)&o, st->st->codecpar->codec_type,
                                   AVMEDIA_TYPE_VIDEO, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
#endif
