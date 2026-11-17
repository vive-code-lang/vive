/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Run the real public parser with a registry and codec callback we can vary. */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/internal.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/parser_internal.h"

static const AVCodecParser *test_next(void **cursor);
static void *test_alloc(size_t bytes);
static void test_freep(void *p);
static void test_free(void *p);
#define av_parser_iterate test_next
#define av_mallocz test_alloc
#define av_freep test_freep
#define av_free test_free
#include "libavcodec/parser.c"
#undef av_parser_iterate
#undef av_mallocz
#undef av_freep
#undef av_free

static uint8_t packet[5] = {1, 2, 3, 4, 5};
static int allocations, released, searches, init_error, fail_at, closes, step;

static void *test_alloc(size_t bytes)
{
    return ++allocations == fail_at ? NULL : av_mallocz(bytes);
}
static void test_freep(void *p)
{
    void *previous;
    memcpy(&previous, p, sizeof(previous));
    released += !!previous;
    av_freep(p);
}
static void test_free(void *p)
{
    released += !!p;
    av_free(p);
}
static int open_codec(AVCodecParserContext *s)
{
    printf("enter %d %d %d %d\n", s->fetch_timestamp, s->pict_type, s->key_frame, s->format);
    s->key_frame = s->format = 45;
    s->dts_sync_point = s->dts_ref_dts_delta = s->pts_dts_delta = 7;
    return init_error;
}
static void close_codec(AVCodecParserContext *s)
{
    closes++;
    printf("close %d %d\n", s->format, !!s->priv_data);
}
static int parse_codec(AVCodecParserContext *s, AVCodecContext *av, const uint8_t **out,
                       int *size, const uint8_t *input, int n)
{
    unsigned marker = 0;
    for (int i = 0; i < (n ? n : AV_INPUT_BUFFER_PADDING_SIZE); i++)
        marker += input[i];
    printf("read %d %d %u %"PRId64" %"PRId64" %"PRId64" %"PRId64"\n",
           step, n, marker, s->pts, s->dts, s->pos, s->cur_offset);
    if (step & 2) {
        s->next_frame_offset -= 13;
        s->cur_offset += 8;
        s->frame_offset += 2;
        s->fetch_timestamp = step & 1;
    }
    av->codec_type = step & 4 ? AVMEDIA_TYPE_AUDIO : AVMEDIA_TYPE_VIDEO;
    s->width = 10 + step;
    s->height = 20 + step;
    s->coded_width = 30 + step;
    s->coded_height = 40 + step;
    s->format = AV_PIX_FMT_RGB24;
    s->field_order = AV_FIELD_BB;
    *size = step % 3 == 0 ? sizeof(packet) : 0;
    *out = packet;
    return step & 1 ? -(step % 7) : n;
}
static const FFCodecParser first = {PARSER_CODEC_LIST(AV_CODEC_ID_AAC), .parse = parse_codec};
static const FFCodecParser video = {PARSER_CODEC_LIST(AV_CODEC_ID_H264, AV_CODEC_ID_LCEVC),
    .priv_data_size = 64, .init = open_codec, .parse = parse_codec, .close = close_codec};

static const AVCodecParser *test_next(void **cursor)
{
    const AVCodecParser *const list[] = {&first.p, &video.p};
    uintptr_t i = (uintptr_t)*cursor;
    searches++;
    if (i == 2)
        return NULL;
    *cursor = (void *)(i + 1);
    return list[i];
}

static void lifecycle(void)
{
    const int ids[] = {AV_CODEC_ID_NONE, AV_CODEC_ID_H264, AV_CODEC_ID_AAC, AV_CODEC_ID_VVC};
    for (unsigned id = 0; id < FF_ARRAY_ELEMS(ids); id++) {
        for (fail_at = 0; fail_at < 3; fail_at++) {
            for (init_error = 0; init_error < 2; init_error++) {
                allocations = released = searches = closes = 0;
                AVCodecParserContext *s = av_parser_init(ids[id]);
                if (s)
                    printf("defaults %d %d %d %d %d\n", s->key_frame, s->format, s->dts_sync_point,
                           s->dts_ref_dts_delta, s->pts_dts_delta);
                int opened = !!s;
                av_parser_close(s);
                printf("life %d %d %d %d %d %d %d %d\n", ids[id], fail_at, init_error, opened,
                       searches, allocations, released, closes);
            }
        }
    }
}

static void packets(enum AVCodecID id)
{
    uint8_t input[32 + AV_INPUT_BUFFER_PADDING_SIZE] = {4, 8, 15, 16, 23, 42};
    init_error = fail_at = allocations = 0;
    AVCodecParserContext *s = av_parser_init(id);
    AVCodecContext av = {0};
    av.codec_id = id;
    for (step = 0; step < 32; step++) {
        uint8_t *out = NULL;
        int size = 0, n = step % 5 ? 1 + step % 22 : 0;
        av.width = step % 4 ? -1 : 99;
        av.height = av.coded_width = av.coded_height = 0;
        av.pix_fmt = step % 4 ? AV_PIX_FMT_NONE : AV_PIX_FMT_GRAY8;
        av.field_order = AV_FIELD_UNKNOWN;
        int used = av_parser_parse2(s, &av, &out, &size, n ? input : NULL, n,
                                    1700 + step, 500 - step, -23 + step * 7);
        printf("result %d %d %d %d %d %d %d %d %d %d %d %d %"PRId64" %"PRId64" %"PRId64
               " %"PRId64" %"PRId64" %"PRId64"\n", id, step, used, size, out == packet,
               !out, av.field_order, av.coded_width, av.coded_height, av.width, av.height,
               av.pix_fmt, s->cur_offset, s->frame_offset, s->next_frame_offset,
               s->last_pts, s->last_dts, s->last_pos);
    }
    av_parser_close(s);
}

int main(void)
{
    lifecycle();
    packets(AV_CODEC_ID_H264);
    packets(AV_CODEC_ID_LCEVC);
    return 0;
}
