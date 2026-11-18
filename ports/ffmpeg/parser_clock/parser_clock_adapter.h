/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PARSER_CLOCK_ADAPTER_H
#define VIVE_FFMPEG_PARSER_CLOCK_ADAPTER_H
#include "parser_clock.h"

typedef struct FFViveParserPacket {
    AVCodecParserContext *s;
    AVCodecContext *av;
    const uint8_t *input;
    int size;
    uint8_t *padding, **output;
    int *produced;
} FFViveParserPacket;

static inline AVCodecParserContext *vpcl_context_at(uint64_t h) { return (AVCodecParserContext *)(uintptr_t)h; }
static inline const FFCodecParser *vpcl_parser_at(uint64_t h) { return ffcodecparser((const AVCodecParser *)(uintptr_t)h); }
static inline FFViveParserPacket *vpcl_call_at(uint64_t h) { return (FFViveParserPacket *)(uintptr_t)h; }

bool vpcl_next(uint64_t cursor, uint64_t codec, uint64_t *next, uint64_t *descriptor, uint64_t *accepted)
{
    void *iterator = (void *)(uintptr_t)cursor;
    const AVCodecParser *parser = av_parser_iterate(&iterator);
    *descriptor = (uintptr_t)parser;
    *next = (uintptr_t)iterator;
    *accepted = parser && vive_parser_accept((const uint8_t *)parser->codec_ids, sizeof(parser->codec_ids),
                                             codec, HAVE_BIGENDIAN);
    return true;
}
bool vpcl_context(uint64_t descriptor, uint64_t *handle)
{
    AVCodecParserContext *s = av_mallocz(sizeof(*s));
    if (s)
        s->parser = (const AVCodecParser *)(uintptr_t)descriptor;
    *handle = (uintptr_t)s;
    return true;
}
bool vpcl_private(uint64_t handle, uint64_t descriptor, uint64_t *allocated)
{
    AVCodecParserContext *s = vpcl_context_at(handle);
    s->priv_data = av_mallocz(vpcl_parser_at(descriptor)->priv_data_size);
    *allocated = !!s->priv_data;
    return true;
}
bool vpcl_seed(uint64_t handle, uint64_t fetch, uint64_t picture)
{
    AVCodecParserContext *s = vpcl_context_at(handle);
    s->fetch_timestamp = fetch;
    s->pict_type = picture;
    return true;
}
bool vpcl_init(uint64_t handle, uint64_t descriptor, uint64_t *status)
{
    const FFCodecParser *parser = vpcl_parser_at(descriptor);
    *status = parser->init ? parser->init(vpcl_context_at(handle)) : 0;
    return true;
}
bool vpcl_defaults(uint64_t handle, uint64_t missing, uint64_t time_unknown)
{
    AVCodecParserContext *s = vpcl_context_at(handle);
    s->key_frame = s->format = (int32_t)missing;
    s->dts_sync_point = s->dts_ref_dts_delta = s->pts_dts_delta = (int32_t)time_unknown;
    return true;
}
bool vpcl_close(uint64_t handle)
{
    AVCodecParserContext *s = vpcl_context_at(handle);
    const FFCodecParser *parser = ffcodecparser(s->parser);
    if (parser->close)
        parser->close(s);
    return true;
}
bool vpcl_release(uint64_t handle)
{
    AVCodecParserContext *s = vpcl_context_at(handle);
    av_freep(&s->priv_data);
    av_free(s);
    return true;
}
bool vpcl_set_stamp(uint64_t handle, uint64_t slot, uint64_t relative)
{
    AVCodecParserContext *s = vpcl_context_at(handle);
    s->dts = s->cur_frame_dts[slot];
    s->pts = s->cur_frame_pts[slot];
    s->pos = s->cur_frame_pos[slot];
    s->offset = relative;
    return true;
}
bool vpcl_clear_stamp(uint64_t handle, uint64_t unknown, uint64_t pos)
{
    AVCodecParserContext *s = vpcl_context_at(handle);
    s->dts = s->pts = unknown;
    s->pos = pos;
    s->offset = 0;
    return true;
}
bool vpcl_begin(uint64_t job, uint64_t current, uint64_t following)
{
    AVCodecParserContext *s = vpcl_call_at(job)->s;
    s->cur_offset = current;
    s->next_frame_offset = following;
    s->flags |= PARSER_FLAG_FETCHED_OFFSET;
    return true;
}
bool vpcl_packet(uint64_t job, uint64_t at, uint64_t start, uint64_t limit,
                 uint64_t pts, uint64_t dts, uint64_t pos)
{
    AVCodecParserContext *s = vpcl_call_at(job)->s;
    s->cur_frame_start_index = at;
    s->cur_frame_offset[at] = start;
    s->cur_frame_end[at] = limit;
    s->cur_frame_pts[at] = pts;
    s->cur_frame_dts[at] = dts;
    s->cur_frame_pos[at] = pos;
    return true;
}
bool vpcl_remember(uint64_t job)
{
    AVCodecParserContext *s = vpcl_call_at(job)->s;
    s->fetch_timestamp = 0;
    s->last_pts = s->pts;
    s->last_dts = s->dts;
    s->last_pos = s->pos;
    ff_fetch_timestamp(s, 0, 0, 0);
    return true;
}
bool vpcl_parse(uint64_t job, uint64_t eof, uint64_t *index, uint64_t *output, uint64_t *video,
                uint64_t *current, uint64_t *frame, uint64_t *following, uint64_t *fetch)
{
    FFViveParserPacket *q = vpcl_call_at(job);
    AVCodecParserContext *s = q->s;
    const uint8_t *input = q->input;
    if (eof) {
        memset(q->padding, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        input = q->padding;
    }
    int n = ffcodecparser(s->parser)->parse(s, q->av, (const uint8_t **)q->output, q->produced,
                                            input, q->size);
    av_assert0(n > -0x20000000);
    *index = n;
    *output = *q->produced;
    *video = q->av->codec_type == AVMEDIA_TYPE_VIDEO;
    *current = s->cur_offset;
    *frame = s->frame_offset;
    *following = s->next_frame_offset;
    *fetch = s->fetch_timestamp;
    return true;
}
bool vpcl_video(uint64_t job, uint64_t *field, uint64_t *cw, uint64_t *ch, uint64_t *width,
                uint64_t *height, uint64_t *fmt, uint64_t *old_field, uint64_t *old_cw,
                uint64_t *old_ch, uint64_t *old_width, uint64_t *old_height, uint64_t *old_fmt)
{
    const FFViveParserPacket *q = vpcl_call_at(job);
    *field = q->s->field_order;      *old_field = q->av->field_order;
    *cw = q->s->coded_width;         *old_cw = q->av->coded_width;
    *ch = q->s->coded_height;        *old_ch = q->av->coded_height;
    *width = q->s->width;            *old_width = q->av->width;
    *height = q->s->height;          *old_height = q->av->height;
    *fmt = q->s->format;             *old_fmt = q->av->pix_fmt;
    return true;
}
bool vpcl_set_video(uint64_t job, uint64_t field, uint64_t cw, uint64_t ch, uint64_t width,
                    uint64_t height, uint64_t format)
{
    AVCodecContext *av = vpcl_call_at(job)->av;
    av->field_order = field; av->coded_width = cw; av->coded_height = ch;
    av->width = width; av->height = height; av->pix_fmt = (int32_t)format;
    return true;
}
bool vpcl_end(uint64_t job, uint64_t current, uint64_t frame, uint64_t following,
              uint64_t fetch, uint64_t clear_output)
{
    FFViveParserPacket *q = vpcl_call_at(job);
    q->s->cur_offset = current;
    q->s->frame_offset = frame;
    q->s->next_frame_offset = following;
    q->s->fetch_timestamp = fetch;
    if (clear_output)
        *q->output = NULL;
    return true;
}

#if FF_API_PARSER_CODECID
av_cold AVCodecParserContext *av_parser_init(int codec_id)
#else
av_cold AVCodecParserContext *av_parser_init(enum AVCodecID codec_id)
#endif
{
    uint64_t context = 0;
    vive_parser_open((uint32_t)codec_id, &context);
    return (AVCodecParserContext *)(uintptr_t)context;
}

void ff_fetch_timestamp(AVCodecParserContext *s, int off, int remove, int fuzzy)
{
    vive_parser_fetch((uint8_t *)s->cur_frame_offset, sizeof(s->cur_frame_offset),
                      (const uint8_t *)s->cur_frame_end, sizeof(s->cur_frame_end),
                      (const uint8_t *)s->cur_frame_dts, sizeof(s->cur_frame_dts),
                      (uintptr_t)s, s->cur_offset, off, s->frame_offset, s->next_frame_offset,
                      remove, fuzzy, HAVE_BIGENDIAN);
}

int av_parser_parse2(AVCodecParserContext *s, AVCodecContext *av, uint8_t **out, int *out_len,
                     const uint8_t *buf, int size, int64_t pts, int64_t dts, int64_t pos)
{
    uint8_t padding[AV_INPUT_BUFFER_PADDING_SIZE];
    FFViveParserPacket job = {s, av, buf, size, padding, out, out_len};
    av_assert1(av->codec_id != AV_CODEC_ID_NONE);
    av_assert1(vive_parser_accept((const uint8_t *)s->parser->codec_ids, sizeof(s->parser->codec_ids),
                                  av->codec_id, HAVE_BIGENDIAN));
    const AVCodecDescriptor *descriptor = avcodec_descriptor_get(av->codec_id);
    uint64_t consumed = 0;
    vive_parser_process((uintptr_t)&job, size, pts, dts, pos, s->flags & PARSER_FLAG_FETCHED_OFFSET,
                        s->cur_offset, s->next_frame_offset, s->cur_frame_start_index, AV_PARSER_PTS_NB,
                        s->cur_frame_end[s->cur_frame_start_index], s->fetch_timestamp,
                        descriptor && (descriptor->props & AV_CODEC_PROP_ENHANCEMENT), &consumed);
    return (int)consumed;
}

#endif
