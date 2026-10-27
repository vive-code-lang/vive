/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#include <assert.h>
#include <limits.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include "libavcodec/bsf.h"
#include "libavcodec/packet.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

static const uint8_t extra[] = {0x45, 0};

static AVBSFContext *open_filter(const char *spec, int with_extra)
{
    AVBSFContext *ctx = NULL;
    assert(av_bsf_list_parse_str(spec, &ctx) == 0);
    ctx->time_base_in = (AVRational){ 1001, 24000 };
    ctx->par_in->codec_id = AV_CODEC_ID_BIN_DATA;
    ctx->par_in->codec_type = AVMEDIA_TYPE_DATA;
    if (with_extra) {
        ctx->par_in->extradata = av_mallocz(sizeof(extra) + AV_INPUT_BUFFER_PADDING_SIZE);
        assert(ctx->par_in->extradata);
        memcpy(ctx->par_in->extradata, extra, sizeof(extra));
        ctx->par_in->extradata_size = sizeof(extra);
    }
    assert(av_bsf_init(ctx) == 0);
    assert(ctx->par_out->codec_id == AV_CODEC_ID_BIN_DATA && ctx->time_base_out.num == 1001 &&
           ctx->time_base_out.den == 24000 && ctx->par_out->extradata_size == ctx->par_in->extradata_size);
    if (with_extra)
        assert(ctx->par_out->extradata != ctx->par_in->extradata &&
               !memcmp(ctx->par_out->extradata, extra, sizeof(extra)));
    return ctx;
}

static int run_bytes(const char *spec, int with_extra, const uint8_t *bytes, int size)
{
    AVBSFContext *ctx = open_filter(spec, with_extra);
    AVPacket *pkt = av_packet_alloc();
    assert(pkt && av_new_packet(pkt, size) == 0);
    memcpy(pkt->data, bytes, size);
    assert(av_bsf_send_packet(ctx, pkt) == 0 && av_bsf_receive_packet(ctx, pkt) == 0);
    printf("%s size=%d bytes=", spec, pkt->size);
    for (int i = 0; i < pkt->size; i++)
        printf("%02x", pkt->data[i]);
    puts("");
    int result = pkt->size;
    av_packet_free(&pkt);
    av_bsf_free(&ctx);
    return result;
}

static void options(void)
{
    const AVBitStreamFilter *dump = av_bsf_get_by_name("dump_extra");
    const AVBitStreamFilter *chomp = av_bsf_get_by_name("chomp");
    assert(dump && chomp && !av_bsf_get_by_name("dump_extradata"));
    assert(!chomp->priv_class && !chomp->codec_ids && !dump->codec_ids && dump->priv_class);
    AVBSFContext *ctx = open_filter("dump_extra", 0);
    const AVOption *freq = av_opt_find(ctx->priv_data, "freq", NULL, 0, 0);
    assert(freq && freq->type == AV_OPT_TYPE_INT && freq->min == 0 && freq->max == 1 &&
           freq->default_val.i64 == 0 && !strcmp(freq->unit, "freq"));
    const char *values[] = { "k", "keyframe", "0", "e", "all", "1", "-1", "2", "bogus" };
    for (size_t i = 0; i < sizeof(values)/sizeof(*values); i++) {
        int ret = av_opt_set(ctx->priv_data, "freq", values[i], 0);
        int64_t value;
        assert(av_opt_get_int(ctx->priv_data, "freq", 0, &value) == 0);
        assert((i < 6 ? ret == 0 : ret < 0) && value == (i >= 3));
        printf("freq %s status=%d value=%d\n", values[i], ret, (int)value);
    }
    av_bsf_free(&ctx);
    const uint8_t zero[] = {0, 0};
    assert(run_bytes("chomp,dump_extra=freq=e", 1, zero, 2) == 2);
    assert(run_bytes("dump_extra=freq=e,chomp", 1, zero, 2) == 1);
    assert(run_bytes("dump_extra=k", 1, zero, 2) == 2);
    assert(run_bytes("dump_extra=e", 0, zero, 2) == 2);
    assert(run_bytes("chomp=freq=all", 1, zero, 2) == 0);
    assert(av_bsf_list_parse_str("dump_extra=unknown=all", &ctx) == AVERROR_OPTION_NOT_FOUND && !ctx);
    ctx = open_filter("dump_extra", 1);
    AVPacket *pkt = av_packet_alloc();
    assert(pkt);
    for (int all = 1; all >= 0; all--) {
        assert(av_new_packet(pkt, 1) == 0);
        *pkt->data = 0x61;
        assert(av_bsf_send_packet(ctx, pkt) == 0);
        assert(av_opt_set_int(ctx->priv_data, "freq", all, 0) == 0);
        assert(av_bsf_receive_packet(ctx, pkt) == 0 && pkt->size == (all ? 3 : 1));
        assert(pkt->data[pkt->size - 1] == 0x61);
        printf("queued freq=%d bytes=%d\n", all, pkt->size);
        av_packet_unref(pkt);
    }
    av_packet_free(&pkt);
    av_bsf_free(&ctx);
}

static void released(void *opaque, uint8_t *bytes)
{
    ++*(int *)opaque;
    av_free(bytes);
}

static void init_failure(const char *name)
{
    AVBSFContext *ctx = NULL;
    const AVBitStreamFilter *filter = av_bsf_get_by_name(name);
    av_max_alloc(1);
    assert(av_bsf_alloc(filter, &ctx) == AVERROR(ENOMEM) && !ctx);
    av_max_alloc(INT_MAX);
    assert(av_bsf_alloc(filter, &ctx) == 0);
    ctx->par_in->extradata = av_mallocz(sizeof(extra) + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(ctx->par_in->extradata);
    ctx->par_in->extradata_size = sizeof(extra);
    memcpy(ctx->par_in->extradata, extra, sizeof(extra));
    av_max_alloc(1);
    assert(av_bsf_init(ctx) == AVERROR(ENOMEM));
    av_max_alloc(INT_MAX);
    assert(av_bsf_init(ctx) == 0 && !memcmp(ctx->par_out->extradata, extra, sizeof(extra)));
    av_bsf_free(&ctx);
    printf("%s allocation/init ENOMEM retried\n", name);
}

static void queued(const char *name)
{
    for (int mode = 0; mode < 3; mode++) {
        AVBSFContext *ctx = open_filter(name, 0);
        AVPacket *pkt = av_packet_alloc();
        int frees = 0;
        assert(pkt);
        pkt->data = av_mallocz(1 + AV_INPUT_BUFFER_PADDING_SIZE);
        assert(pkt->data);
        pkt->buf = av_buffer_create(pkt->data, 1 + AV_INPUT_BUFFER_PADDING_SIZE, released, &frees, 0);
        assert(pkt->buf);
        pkt->size = 1;
        assert(av_bsf_send_packet(ctx, pkt) == 0 && !pkt->data && frees == 0);
        if (mode == 2) {
            assert(av_bsf_send_packet(ctx, pkt) == 0);
            assert(av_bsf_receive_packet(ctx, pkt) == AVERROR_EOF && frees == 0);
        }
        if (mode != 1) {
            av_bsf_flush(ctx);
            assert(frees == 1 && av_bsf_receive_packet(ctx, pkt) == AVERROR(EAGAIN));
        }
        av_bsf_free(&ctx);
        assert(frees == 1);
        av_packet_free(&pkt);
    }
    printf("%s pending flush/free/drain: one release each\n", name);
}

static void side_only(const char *spec, int expected)
{
    AVBSFContext *ctx = open_filter(spec, 1);
    AVPacket *pkt = av_packet_alloc();
    assert(pkt);
    uint8_t *side = av_packet_new_side_data(pkt, AV_PKT_DATA_STRINGS_METADATA, 3);
    assert(side);
    memcpy(side, "a\0", 3);
    av_max_alloc(1);
    assert(av_bsf_send_packet(ctx, pkt) == AVERROR(ENOMEM));
    av_max_alloc(INT_MAX);
    assert(!pkt->data && pkt->side_data_elems == 1 && pkt->side_data[0].data == side);
    assert(av_bsf_send_packet(ctx, pkt) == 0 && !pkt->side_data);
    assert(av_bsf_receive_packet(ctx, pkt) == 0 && pkt->size == expected && pkt->side_data_elems == 1);
    assert(!memcmp(pkt->side_data[0].data, "a\0", 3));
    if (expected) assert(!memcmp(pkt->data, extra, sizeof(extra)));
    printf("%s side-data-only bytes=%d send ENOMEM retried\n", spec, expected);
    av_packet_free(&pkt);
    av_bsf_free(&ctx);
}

static pthread_mutex_t nested_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t both_inside = PTHREAD_COND_INITIALIZER;
static int arrivals;

struct Nested { AVBSFContext *chomp; AVPacket *packet; int value, frees; };

static void release_with_nested_receive(void *opaque, uint8_t *data)
{
    struct Nested *n = opaque;
    /* Hold both outer callbacks live, then receive on a different context in each thread. */
    pthread_mutex_lock(&nested_lock);
    if (++arrivals == 2) pthread_cond_broadcast(&both_inside);
    while (arrivals != 2) pthread_cond_wait(&both_inside, &nested_lock);
    pthread_mutex_unlock(&nested_lock);
    assert(av_bsf_receive_packet(n->chomp, n->packet) == 0);
    assert(n->packet->size == 1 && *n->packet->data == n->value);
    ++n->frees;
    av_free(data);
}

static void *concurrent_receive(void *opaque)
{
    struct Nested *n = opaque;
    AVBSFContext *dump = open_filter("dump_extra=e", 1);
    n->chomp = open_filter("chomp", 0);
    n->packet = av_packet_alloc();
    AVPacket *outer = av_packet_alloc();
    assert(n->packet && outer && av_new_packet(n->packet, 2) == 0);
    n->packet->data[0] = n->value;
    n->packet->data[1] = 0;
    assert(av_bsf_send_packet(n->chomp, n->packet) == 0);
    outer->data = av_mallocz(1 + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(outer->data);
    outer->buf = av_buffer_create(outer->data, 1 + AV_INPUT_BUFFER_PADDING_SIZE, release_with_nested_receive, n, 0);
    assert(outer->buf);
    *outer->data = n->value;
    outer->size = 1;
    assert(av_bsf_send_packet(dump, outer) == 0 && av_bsf_receive_packet(dump, outer) == 0);
    assert(n->frees == 1 && outer->size == 3 && outer->data[2] == n->value);
    av_packet_free(&outer);
    av_packet_free(&n->packet);
    av_bsf_free(&dump);
    av_bsf_free(&n->chomp);
    return NULL;
}

static void concurrent(void)
{
    struct Nested n[] = { { .value = 0x51 }, { .value = 0x52 } };
    pthread_t threads[2];
    for (int i = 0; i < 2; i++) assert(pthread_create(&threads[i], NULL, concurrent_receive, &n[i]) == 0);
    for (int i = 0; i < 2; i++) assert(pthread_join(threads[i], NULL) == 0);
    puts("two simultaneous dump_extra callbacks each delivered its own nested chomp packet");
}

struct Mapping { size_t size; int freed; };

static void unmap(void *opaque, uint8_t *data)
{
    struct Mapping *map = opaque;
    assert(munmap(data, map->size) == 0);
    ++map->freed;
}

static void overflow(int offset, int duplicate)
{
    int size = INT_MAX - (int)sizeof(extra) + offset;
    int expected = duplicate ? 0 : offset < 0 ? AVERROR(EINVAL) : AVERROR(ERANGE);
    struct Mapping map = { (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE, 0 };
    AVBSFContext *ctx = open_filter("dump_extra=freq=all", 1);
    AVPacket *pkt = av_packet_alloc();
    assert(pkt);
    uint8_t *data = mmap(NULL, map.size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(data != MAP_FAILED);
    if (duplicate) memcpy(data, extra, sizeof(extra));
    pkt->buf = av_buffer_create(data, map.size, unmap, &map, 0);
    assert(pkt->buf);
    pkt->data = data;
    pkt->size = size;
    assert(av_bsf_send_packet(ctx, pkt) == 0);
    int ret = av_bsf_receive_packet(ctx, pkt);
    assert(ret == expected && (duplicate ? pkt->data == data && pkt->size == size : !pkt->buf));
    av_packet_unref(pkt);
    assert(map.freed == 1 && av_bsf_receive_packet(ctx, pkt) == AVERROR(EAGAIN));
    printf("size=%d duplicate=%d status=%d releases=%d\n", size, duplicate, ret, map.freed);
    av_packet_free(&pkt);
    av_bsf_free(&ctx);
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "chomp-control")) {
        const uint8_t bytes[] = { 0x61, 0, 0 };
        run_bytes("chomp", 0, bytes, sizeof(bytes));
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "freq-control")) {
        const uint8_t bytes[] = { 0x61, 0, 0 };
        run_bytes("dump_extra=freq=all", 1, bytes, sizeof(bytes));
        return 0;
    }
    options();
    init_failure("chomp");
    init_failure("dump_extra");
    queued("chomp");
    queued("dump_extra");
    side_only("chomp", 0);
    side_only("dump_extra=freq=all", sizeof(extra));
    concurrent();
    overflow(-1, 0);
    overflow(0, 0);
    overflow(1, 0);
    overflow(1, 1);
    return 0;
}
