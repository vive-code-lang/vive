/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/buffer.h"
#include "libavutil/mem.h"

#ifndef FILTER_NAME
#if defined(ANNEXB_TEST_VVC)
#define FILTER_NAME "vvc_mp4toannexb"
#define INPUT_CODEC AV_CODEC_ID_VVC
#elif defined(ANNEXB_TEST_HEVC)
#define FILTER_NAME "hevc_mp4toannexb"
#define INPUT_CODEC AV_CODEC_ID_HEVC
#else
#define FILTER_NAME "h264_mp4toannexb"
#define INPUT_CODEC AV_CODEC_ID_H264
#endif
#endif

#ifndef INPUT_BUFFER_FLAGS
#define INPUT_BUFFER_FLAGS 0
#endif

static char fault;
static int remaining, hits;

static int fail(char kind)
{
    if (kind != fault || --remaining)
        return 0;
    ++hits;
    fault = 0;
    return 1;
}

int __real_av_new_packet(AVPacket *, int);
int __wrap_av_new_packet(AVPacket *p, int size)
{
    return fail('a') ? AVERROR(ENOMEM) : __real_av_new_packet(p, size);
}
#if defined(ANNEXB_TEST_HEVC) || defined(ANNEXB_TEST_VVC)
int __real_av_grow_packet(AVPacket *, int);
int __wrap_av_grow_packet(AVPacket *p, int n)
{
    if (!fail('g'))
        return __real_av_grow_packet(p, n);
    av_max_alloc(1);
    int rc = __real_av_grow_packet(p, n);
    av_max_alloc(INT_MAX);
    return rc;
}
#endif
int __real_av_packet_copy_props(AVPacket *, const AVPacket *);
int __wrap_av_packet_copy_props(AVPacket *p, const AVPacket *src)
{
    if (fail('p'))
        return AVERROR(ENOMEM);
    if (!fail('o'))
        return __real_av_packet_copy_props(p, src);
    av_max_alloc(1);
    int rc = __real_av_packet_copy_props(p, src);
    av_max_alloc(INT_MAX);
    return rc;
}
void *__real_av_fast_realloc(void *, unsigned *, size_t);
void *__wrap_av_fast_realloc(void *ptr, unsigned *cap, size_t size)
{
    if (fail('c'))
        return NULL;
    if (!fail('m'))
        return __real_av_fast_realloc(ptr, cap, size);
    av_max_alloc(1);
    void *ret = __real_av_fast_realloc(ptr, cap, size);
    av_max_alloc(INT_MAX);
    return ret;
}
int __real_av_reallocp(void *, size_t);
int __wrap_av_reallocp(void *ptr, size_t size)
{
    if (fail('b')) {
        av_freep(ptr);
        return AVERROR(ENOMEM);
    }
    return __real_av_reallocp(ptr, size);
}

typedef struct {
    uint8_t *data;
    int data_done, meta_done;
} Owner;
static Owner owners[64];
static int serial;

static void release(void *counter, uint8_t *data)
{
    ++*(int *)counter;
    av_free(data);
}

static uint8_t *decode(const char *s, int *size)
{
    *size = strlen(s) / 2;
    uint8_t *data = av_mallocz(*size + AV_INPUT_BUFFER_PADDING_SIZE);
    for (int i = 0; i < *size; ++i) {
        unsigned byte;
        sscanf(s + 2*i, "%2x", &byte);
        data[i] = byte;
    }
    return data;
}

static void hex(const uint8_t *data, size_t size)
{
    for (size_t i = 0; i < size; ++i)
        printf("%02x", data[i]);
}

static void extra(AVBSFContext *ctx)
{
    printf("C\t");
    hex(ctx->par_out->extradata,ctx->par_out->extradata_size);
    putchar('\n');
}

static AVPacket *packet(const char *bytes, const char *side)
{
    int id = ++serial, size;
    AVPacket *p = av_packet_alloc();
    Owner *o = owners + id;
    o->data = decode(bytes, &size);
    p->size = size;
    p->data = o->data;
    p->buf = av_buffer_create(o->data, size + AV_INPUT_BUFFER_PADDING_SIZE, release, &o->data_done, INPUT_BUFFER_FLAGS);
    uint8_t *meta = av_malloc(1);
    *meta = id;
    p->opaque_ref = av_buffer_create(meta, 1, release, &o->meta_done, 0);
    p->opaque = o;
    p->pts = 3403 + id;
    p->dts = -702 + id;
    p->duration = 333;
    p->time_base = (AVRational){ 1, 1000 };
    p->pos = id * 29;
    p->flags = id & 1 ? AV_PKT_FLAG_CORRUPT : AV_PKT_FLAG_DISCARD;
    p->stream_index = id % 3;
    uint8_t *tag = av_packet_new_side_data(p, AV_PKT_DATA_STRINGS_METADATA, 4);
    memcpy(tag, (uint8_t[]){'v', 0, 'A' + id, 0}, 4);
    if (side) {
        uint8_t *config = decode(side, &size);
        av_packet_add_side_data(p, AV_PKT_DATA_NEW_EXTRADATA, config, size);
    }
    return p;
}

static void show(char op, AVPacket *p)
{
    const Owner *o = p->opaque;
    int id = o ? (int)(o - owners) : 0;
    printf("%c\t%d\t%d\t%"PRId64"\t%"PRId64"\t%"PRId64"\t%d\t%d\t%"PRId64"\t%d/%d\t%d\t%d\t",
           op, id, p->opaque_ref ? p->opaque_ref->data[0] : 0, p->pts, p->dts,
           p->duration, p->flags, p->stream_index, p->pos, p->time_base.num, p->time_base.den,
           o && !o->data_done && p->data == o->data, p->buf ? av_buffer_get_ref_count(p->buf) : 0);
    for (int i = 0; i < p->side_data_elems; ++i) {
        printf("%d=", p->side_data[i].type);
        hex(p->side_data[i].data, p->side_data[i].size);
        putchar(',');
    }
    putchar('\t');
    hex(p->data, p->size);
    putchar('\n');
}

static void arm(const char *s)
{
    fault = s[0];
    remaining = atoi(s+1);
}

/* P:pts:dts:hex[:new_extradata] sends explicit clocks. R/H:limit narrows
 * FFmpeg's public allocation limit for one receive. */
int main(int argc, char **argv)
{
    if (argc < 2)
        return 2;
    if (getenv("ANNEX_DEBUG"))
        av_log_set_level(AV_LOG_DEBUG);
    AVBSFContext *ctx = NULL;
    const AVBitStreamFilter *filter = av_bsf_get_by_name(FILTER_NAME);
    if (!filter || av_bsf_alloc(filter, &ctx) < 0)
        return 2;
    ctx->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    ctx->par_in->codec_id = INPUT_CODEC;
    ctx->time_base_in = (AVRational){1,90000};
    if (*argv[1])
        ctx->par_in->extradata = decode(argv[1], &ctx->par_in->extradata_size);
    const char *init_fault = getenv("ANNEX_INIT_FAULT");
    if (init_fault)
        arm(init_fault);
    int ret = av_bsf_init(ctx);
    printf("I\t%d\t%d\n", ret, hits);
    extra(ctx);
    AVPacket *held[64] = {0};
    int count = 0;
    for (int a = 2; ret >= 0 && a < argc; ++a) {
        char *op = argv[a];
        switch (op[0]) {
        case 'P': case 'S': {
            char *bytes = op + 2;
            int64_t pts = 0, dts = 0;
            if (*op == 'P') {
                pts = strtoll(bytes, &bytes, 10);
                dts = strtoll(bytes + 1, &bytes, 10);
                ++bytes;
            }
            char *side = strchr(bytes, ':');
            if (side)
                *side++ = 0;
            AVPacket *p = packet(bytes, side);
            if (*op == 'P') {
                p->pts = pts;
                p->dts = dts;
            }
            int rc = av_bsf_send_packet(ctx, p);
            printf("S\t%d\t%d\t%d\n", serial, rc, p->size);
            av_packet_free(&p);
            break;
        }
        case 'R': case 'H': {
            AVPacket *p = av_packet_alloc();
            if (op[1] == ':')
                av_max_alloc(strtoull(op + 2, NULL, 10));
            int rc = av_bsf_receive_packet(ctx, p);
            if (op[1] == ':')
                av_max_alloc(INT_MAX);
            printf("R\t%d\t%d\n", rc, hits);
            extra(ctx);
            if (rc >= 0) {
                show('P', p);
                if (*op == 'H')
                    held[count++] = p;
            }
            if (rc < 0 || *op != 'H')
                av_packet_free(&p);
            break;
        }
        case '!': arm(op+1); break;
        case 'F': av_bsf_flush(ctx); puts("F"); break;
        case 'E': printf("E\t%d\n", av_bsf_send_packet(ctx,NULL)); break;
        case 'X': av_bsf_free(&ctx); puts("X"); break;
        case 'T': for (int i=0; i<count; ++i) show('T',held[i]); break;
        case 'U': for (int i=0; i<count; ++i) av_packet_free(&held[i]); count=0; break;
        case 'L':
            for (int i=1; i<=serial; ++i) printf("L\t%d\t%d\t%d\n",i,owners[i].data_done,owners[i].meta_done);
            break;
        default: return 2;
        }
    }
    av_bsf_free(&ctx);
    for (int i=0; i<count; ++i)
        av_packet_free(&held[i]);
    for (int i=1; i<=serial; ++i) {
        printf("D\t%d\t%d\t%d\n",i,owners[i].data_done,owners[i].meta_done);
        if (owners[i].data_done != 1 || owners[i].meta_done != 1)
            return 3;
    }
    return 0;
}
