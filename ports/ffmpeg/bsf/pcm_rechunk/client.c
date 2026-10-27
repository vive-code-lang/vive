/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/buffer.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

/* GNU ld wraps references from the real filter object, while all other calls
 * still reach FFmpeg. A failed receive can be retried on the same instance. */
static char fault;
static int nth, hits;
static int fail(char kind)
{
    if (kind != fault || --nth > 0)
        return 0;
    fault = 0;
    ++hits;
    return 1;
}

AVPacket *__real_av_packet_alloc(void);
AVPacket *__wrap_av_packet_alloc(void)
{
    if (!fail('i'))
        return __real_av_packet_alloc();
    av_max_alloc(1);
    AVPacket *p = __real_av_packet_alloc();
    av_max_alloc(INT_MAX);
    return p;
}
int __real_av_new_packet(AVPacket *, int);
int __wrap_av_new_packet(AVPacket *p, int n)
{
    if (!fail('a'))
        return __real_av_new_packet(p, n);
    av_max_alloc(1);
    int ret = __real_av_new_packet(p, n);
    av_max_alloc(INT_MAX);
    return ret;
}
int __real_av_packet_copy_props(AVPacket *, const AVPacket *);
int __wrap_av_packet_copy_props(AVPacket *dst, const AVPacket *src)
{
    if (fail('p'))
        return AVERROR(ENOMEM);
    if (!fail('m'))
        return __real_av_packet_copy_props(dst, src);
    /* Permit the opaque reference. Refuse the padded side-data allocation. */
    av_max_alloc(sizeof(AVBufferRef));
    int ret = __real_av_packet_copy_props(dst, src);
    av_max_alloc(INT_MAX);
    printf("M\t%d\t%d\t%d\t%d\n", ret, !!dst->opaque_ref, dst->side_data_elems,
           av_buffer_get_ref_count(src->opaque_ref));
    return ret;
}
int __real_av_packet_ref(AVPacket *, const AVPacket *);
int __wrap_av_packet_ref(AVPacket *dst, const AVPacket *src)
{
    if (!fail('r'))
        return __real_av_packet_ref(dst, src);
    av_max_alloc(1);
    int ret = __real_av_packet_ref(dst, src);
    av_max_alloc(INT_MAX);
    return ret;
}

typedef struct Owner {
    int used, data_freed, opaque_freed;
    uint8_t *data;
} Owner;

static Owner owners[32];

static void freed(void *counter, uint8_t *data)
{
    ++*(int *)counter;
    av_free(data);
}

static AVPacket *packet(int id, int size, int64_t pts, int64_t dts)
{
    Owner *o = &owners[id];
    AVPacket *p = av_packet_alloc();
    uint8_t *meta = av_malloc(1);
    o->used = 1;
    o->data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    for (int j = 0; j < size; ++j)
        o->data[j] = 29 * id + 13 * j;
    *meta = id;
    p->buf = av_buffer_create(o->data, size + AV_INPUT_BUFFER_PADDING_SIZE, freed, &o->data_freed, 0);
    p->opaque_ref = av_buffer_create(meta, 1, freed, &o->opaque_freed, 0);
    p->opaque = o;
    p->data = o->data;
    p->size = size;
    p->pts = pts;
    p->dts = dts;
    p->duration = 37;
    p->stream_index = id % 3 + 1;
    p->pos = 1000 + id;
    p->flags = id & 1 ? AV_PKT_FLAG_KEY | AV_PKT_FLAG_CORRUPT : AV_PKT_FLAG_DISCARD;
    p->time_base = (AVRational){2, id + 5};
    uint8_t *side = av_packet_new_side_data(p, AV_PKT_DATA_STRINGS_METADATA, 4);
    memcpy(side, (uint8_t[]){'i', 0, (uint8_t)('A' + id), 0}, 4);
    return p;
}

static void hex(const uint8_t *data, size_t size)
{
    for (size_t i = 0; i < size; ++i)
        printf("%02x", data[i]);
}

static void observe(char event, const AVPacket *p)
{
    int source = 0;
    for (int i = 1; i < 32; ++i)
        if (owners[i].used && !owners[i].data_freed && p->buf->data == owners[i].data)
            source = i;
    printf("%c\t%"PRId64"\t%"PRId64"\t%"PRId64"\t%d\t%d\t%"PRId64
           "\t%d/%d\t%d\t%td\t%d\t%d\t%td\t%d\t", event, p->pts, p->dts, p->duration,
           p->stream_index, p->flags, p->pos, p->time_base.num, p->time_base.den,
           source, p->data - p->buf->data, av_buffer_get_ref_count(p->buf),
           p->opaque_ref ? p->opaque_ref->data[0] : 0,
           p->opaque ? (Owner *)p->opaque - owners : 0, p->side_data_elems);
    for (int i = 0; i < p->side_data_elems; ++i) {
        printf("%d=", p->side_data[i].type);
        hex(p->side_data[i].data, p->side_data[i].size);
    }
    putchar('\t');
    hex(p->data, p->size);
    putchar('\n');
}

/* CODEC CHANNELS RATE TIMEBASE_DEN CHUNK PAD FRAME ALIASES SHELL_FAULT, then actions.
 * Each successful H is held across subsequent operations, including X (close). */
int main(int argc, char **argv)
{
    const AVBitStreamFilter *filter = av_bsf_get_by_name("pcm_rechunk");
    if (!filter || argc < 2)
        return 2;
    if (!strcmp(argv[1], "list")) {
        for (const enum AVCodecID *id = filter->codec_ids; *id != AV_CODEC_ID_NONE; ++id)
            printf("%s\t%d\n", avcodec_get_name(*id), av_get_bits_per_sample(*id));
        return 0;
    }
    if (argc < 10)
        return 2;
    av_log_set_level(AV_LOG_QUIET);
    const AVCodecDescriptor *desc = avcodec_descriptor_get_by_name(argv[1]);
    AVBSFContext *ctx = NULL;
    if (!desc || av_bsf_alloc(filter, &ctx) < 0)
        return 2;
    ctx->par_in->codec_type = AVMEDIA_TYPE_AUDIO;
    ctx->par_in->codec_id = desc->id;
    av_channel_layout_default(&ctx->par_in->ch_layout, atoi(argv[2]));
    ctx->par_in->sample_rate = atoi(argv[3]);
    ctx->time_base_in = (AVRational){1, atoi(argv[4])};
    int aliases = atoi(argv[8]);
    printf("O\t%d\t%d\t%d\n",
           av_opt_set(ctx->priv_data, aliases ? "n" : "nb_out_samples", argv[5], 0),
           av_opt_set(ctx->priv_data, aliases ? "p" : "pad", argv[6], 0),
           av_opt_set(ctx->priv_data, aliases ? "r" : "frame_rate", argv[7], 0));
    nth = atoi(argv[9]);
    fault = nth ? 'i' : 0;
    int rc = av_bsf_init(ctx);
    printf("I\t%d\t%d/%d\t%d\n", rc, ctx->time_base_out.num, ctx->time_base_out.den, hits);
    fault = 0;
    AVPacket *held[32] = {0};
    int count = 0;
    for (int a = 10; rc >= 0 && a < argc; ++a) {
        const char *op = argv[a];
        if (*op == 'S') {
            int id, size;
            int64_t pts, dts;
            if (sscanf(op, "S:%d:%d:%"SCNd64":%"SCNd64, &id, &size, &pts, &dts) != 4)
                return 2;
            AVPacket *p = packet(id, size, pts, dts);
            int status = av_bsf_send_packet(ctx, p);
            printf("S\t%d\t%d\t%d\n", id, status, p->size);
            av_packet_free(&p);
        } else if (*op == 'H' || *op == 'R') {
            AVPacket *p = av_packet_alloc();
            int status = av_bsf_receive_packet(ctx, p);
            printf("R\t%d\t%d\n", status, hits);
            if (status >= 0) {
                observe('P', p);
                if (*op == 'H')
                    held[count++] = p;
            }
            if (status < 0 || *op != 'H')
                av_packet_free(&p);
        } else if (*op == '!') {
            fault = op[1]; nth = 1;
        } else if (*op == 'E') {
            printf("E\t%d\n", av_bsf_send_packet(ctx, NULL));
        } else if (*op == 'F') {
            av_bsf_flush(ctx);
            puts("F");
        } else if (*op == 'X') {
            av_bsf_free(&ctx);
            puts("X");
        } else if (*op == 'T') {
            for (int i = 0; i < count; ++i)
                observe('T', held[i]);
        } else if (*op == 'U') {
            for (int i = 0; i < count; ++i)
                av_packet_free(&held[i]);
            count = 0;
        } else if (*op == 'L') {
            for (int i = 1; i < 32; ++i)
                if (owners[i].used)
                    printf("L\t%d\t%d\t%d\n", i, owners[i].data_freed, owners[i].opaque_freed);
        } else {
            return 2;
        }
    }
    av_bsf_free(&ctx);
    for (int i = 0; i < count; ++i)
        av_packet_free(&held[i]);
    for (int i = 1; i < 32; ++i) {
        if (!owners[i].used)
            continue;
        printf("D\t%d\t%d\t%d\n", i, owners[i].data_freed, owners[i].opaque_freed);
        if (owners[i].data_freed != 1 || owners[i].opaque_freed != 1)
            return 3;
    }
    return 0;
}
