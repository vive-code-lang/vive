/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

typedef struct {
    int pts, dts, size;
    uint8_t *data;
} Sample;

typedef struct {
    const Sample *sample;
    int64_t dts, duration, expected_pts;
    unsigned flags;
    bool seen;
} Sent;

static FILE *payloads;
static Sent *sent;
static size_t inputs, outputs, specified_pts, missing_pts, missing_dts, released;
static unsigned refused, flushes;

static void logger(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_DEBUG)
        vfprintf(stderr, format, args);
}

static int read_int(FILE *f)
{
    uint8_t bytes[4];
    assert(fread(bytes, 1, 4, f) == 4);
    return (int32_t)AV_RL32(bytes);
}

static Sample *load(const char *path, int *count)
{
    FILE *f = fopen(path, "rb");
    assert(f);
    *count = read_int(f);
    Sample *items = calloc(*count, sizeof(*items));
    assert(items);
    for (int i = 0; i < *count; i++) {
        Sample *s = items + i;
        s->pts = read_int(f);
        s->dts = read_int(f);
        s->size = read_int(f);
        s->data = malloc(s->size);
        assert(s->data && fread(s->data, 1, s->size, f) == s->size);
    }
    assert(fgetc(f) == EOF);
    fclose(f);
    return items;
}

static void release_payload(void *opaque, uint8_t *data)
{
    released++;
    av_free(data);
}

static AVBSFContext *start(enum AVCodecID codec, const uint8_t *extra, int extra_size)
{
    const AVBitStreamFilter *filter = av_bsf_get_by_name("dts2pts");
    AVBSFContext *ctx = NULL;
    assert(filter && av_bsf_alloc(filter, &ctx) == 0);
    ctx->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    ctx->par_in->codec_id = codec;
    ctx->par_in->video_delay = 2;
    ctx->time_base_in = (AVRational){ 1, 90000 };
    if (extra_size) {
        ctx->par_in->extradata = av_mallocz(extra_size + AV_INPUT_BUFFER_PADDING_SIZE);
        ctx->par_in->extradata_size = extra_size;
        memcpy(ctx->par_in->extradata, extra, extra_size);
    }
    assert(av_bsf_init(ctx) == 0);
    return ctx;
}

static void send_input(AVBSFContext *ctx, const Sample *s, int64_t dts, int64_t pts,
                       int64_t duration, int64_t expected)
{
    AVPacket *p = av_packet_alloc();
    unsigned flags = inputs % 2 ? AV_PKT_FLAG_KEY : AV_PKT_FLAG_DISPOSABLE;
    uint8_t *storage = av_mallocz(s->size + 5 + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(p && storage);
    p->buf = av_buffer_create(storage, s->size + 5 + AV_INPUT_BUFFER_PADDING_SIZE,
                              release_payload, NULL, 0);
    assert(p->buf);
    p->data = storage + 5;
    p->size = s->size;
    memcpy(p->data, s->data, p->size);
    p->pts = pts;
    p->dts = dts;
    p->duration = duration;
    p->pos = inputs;
    p->flags = flags;
    p->stream_index = 7;
    p->time_base = (AVRational){ 1, 90000 };
    uint8_t *side = av_packet_new_side_data(p, AV_PKT_DATA_A53_CC, 8);
    assert(side);
    AV_WL64(side, inputs);
    sent = realloc(sent, (inputs + 1) * sizeof(*sent));
    assert(sent);
    sent[inputs] = (Sent){ s, dts, duration, expected, flags };
    printf("send %zu %"PRId64" %"PRId64" %"PRId64" %d\n", inputs, pts, dts, duration, p->size);
    inputs++;
    assert(av_bsf_send_packet(ctx, p) == 0 && !p->buf);
    av_packet_free(&p);
}

static int receive(AVBSFContext *ctx)
{
    AVPacket *p = av_packet_alloc();
    int ret;
    assert(p);
    while ((ret = av_bsf_receive_packet(ctx, p)) == 0) {
        assert(p->pos >= 0 && (size_t)p->pos < inputs);
        Sent *in = sent + p->pos;
        size_t size;
        const uint8_t *side = av_packet_get_side_data(p, AV_PKT_DATA_A53_CC, &size);
        assert(!in->seen && p->dts == in->dts && p->duration == in->duration);
        assert(p->flags == in->flags && p->stream_index == 7);
        assert(p->time_base.num == 1 && p->time_base.den == 90000);
        assert(p->side_data_elems == 1 && side && size == 8 && AV_RL64(side) == p->pos);
        assert(p->size == in->sample->size && !memcmp(p->data, in->sample->data, p->size));
        if (in->expected_pts != AV_NOPTS_VALUE) {
            if (p->pts != in->expected_pts)
                fprintf(stderr, "packet %"PRId64": expected %"PRId64", received %"PRId64"\n",
                        p->pos, in->expected_pts, p->pts);
            assert(p->pts == in->expected_pts);
            specified_pts++;
        }
        missing_pts += p->pts == AV_NOPTS_VALUE;
        missing_dts += p->dts == AV_NOPTS_VALUE;
        printf("out %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d\n",
               p->pos, p->pts, p->dts, p->duration, p->size, p->flags);
        assert(fwrite(p->data, 1, p->size, payloads) == p->size);
        in->seen = true;
        outputs++;
        av_packet_unref(p);
    }
    printf("receive %d\n", ret);
    av_packet_free(&p);
    return ret;
}

static void finish(AVBSFContext *ctx)
{
    assert(av_bsf_send_packet(ctx, NULL) == 0);
    assert(receive(ctx) == AVERROR_EOF);
    assert(receive(ctx) == AVERROR_EOF);
}

static void flush(AVBSFContext *ctx)
{
    av_bsf_flush(ctx);
    flushes++;
    assert(receive(ctx) == AVERROR(EAGAIN));
}

static void sequence(AVBSFContext *ctx, const Sample *samples, int n, int count, bool gaps)
{
    for (int j = 0; j < count; j++) {
        const Sample *s = samples + j % n;
        int base = j / n * n;
        int64_t dts = 4 * (base + s->dts);
        int64_t pts = AV_NOPTS_VALUE, duration = 4;
        int64_t expected = j < n && (count > n || j < n - 2) && !gaps ? 4 * s->pts : AV_NOPTS_VALUE;
        if (gaps) {
            dts = j % 3 ? dts - 87 : AV_NOPTS_VALUE;
            pts = j % 2 ? -25000 - j : AV_NOPTS_VALUE;
            duration = j % 5 == 0 ? 0 : 3 + j % 4;
        }
        send_input(ctx, s, dts, pts, duration, expected);
        assert(receive(ctx) == AVERROR(EAGAIN));
    }
}

// Extract Annex B parameter sets from the encoder's first access unit, then
// start on an inter picture and put two distinct pictures into one packet.
static void start_mid_gop(enum AVCodecID codec, const Sample *samples, int n)
{
    const Sample *first = samples;
    int prefix = 0;
    for (int i = 0; i + 4 < first->size; i++) {
        const uint8_t *e = first->data + i;
        int code = AV_RB32(e) == 1 ? 4 : AV_RB24(e) == 1 ? 3 : 0;
        if (!code)
            continue;
        int kind = codec == AV_CODEC_ID_H264 ? e[code] & 31 : (e[code] >> 1) & 63;
        if (codec == AV_CODEC_ID_H264 ? kind == 5 : kind < 32) {
            prefix = i;
            break;
        }
        i += code - 1;
    }
    assert(prefix > 0);
    AVBSFContext *ctx = start(codec, first->data, prefix);
    Sample pair = { .size = samples[1].size + samples[2].size };
    pair.data = malloc(pair.size);
    assert(pair.data);
    memcpy(pair.data, samples[1].data, samples[1].size);
    memcpy(pair.data + samples[1].size, samples[2].data, samples[2].size);
    size_t prior = outputs;
    send_input(ctx, &pair, 0, AV_NOPTS_VALUE, 5, AV_NOPTS_VALUE);
    assert(receive(ctx) == AVERROR(EAGAIN));
    for (int i = 3; i < n; i++) {
        send_input(ctx, samples + i, 5 * i, AV_NOPTS_VALUE, 5, AV_NOPTS_VALUE);
        assert(receive(ctx) == AVERROR(EAGAIN));
    }
    finish(ctx);
    assert(outputs - prior == n - 2);
    av_bsf_free(&ctx);
    free(pair.data);
}

static void exercise(enum AVCodecID codec, const char *path)
{
    int n;
    Sample *samples = load(path, &n);
    AVBSFContext *ctx = start(codec, NULL, 0);
    size_t prior = outputs;
    assert(receive(ctx) == AVERROR(EAGAIN));
    // More complete GOPs than either codec's FIFO depth: emit at capacity,
    // wrap GOP identifiers, remove live nodes, then reconstruct the EOF tail.
    sequence(ctx, samples, n, 70 * n, false);
    finish(ctx);
    assert(outputs - prior == 70 * n);
    flush(ctx);
    prior = outputs;
    sequence(ctx, samples, n, 5, true);
    assert(outputs == prior);
    flush(ctx);
    sequence(ctx, samples, n, 8 * n, true);
    finish(ctx);
    assert(outputs - prior == 8 * n);
    av_bsf_free(&ctx);

    static const uint8_t bad_extra[] = { 0xff, 0xff, 0xff };
    ctx = start(codec, bad_extra, sizeof(bad_extra));
    av_bsf_free(&ctx);
    ctx = start(codec, NULL, 0);
    static uint8_t bad_avc[] = { 0, 0, 1, 0x67, 0x42 };
    static uint8_t bad_hevc[] = { 0, 0, 1, 0x40, 1 };
    static uint8_t avc_aud[] = { 0, 0, 1, 9, 0xf0 };
    static uint8_t hevc_aud[] = { 0, 0, 1, 0x46, 1, 0x50 };
    Sample bad = codec == AV_CODEC_ID_H264 ?
        (Sample){ .size = sizeof(bad_avc), .data = bad_avc } :
        (Sample){ .size = sizeof(bad_hevc), .data = bad_hevc };
    Sample aud = codec == AV_CODEC_ID_H264 ?
        (Sample){ .size = sizeof(avc_aud), .data = avc_aud } :
        (Sample){ .size = sizeof(hevc_aud), .data = hevc_aud };
    for (int i = 0; i < 2; i++) {
        send_input(ctx, i ? &aud : &bad, 6, 7, 1, AV_NOPTS_VALUE);
        assert(receive(ctx) == AVERROR_INVALIDDATA);
        refused++;
    }
    prior = outputs;
    sequence(ctx, samples, n, n, false);
    finish(ctx);
    assert(outputs - prior == n);
    av_bsf_free(&ctx);
    start_mid_gop(codec, samples, n);
    assert(released == inputs);
    for (int i = 0; i < n; i++)
        free(samples[i].data);
    free(samples);
}

int main(int argc, char **argv)
{
    assert(argc >= 4);
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(logger);
    payloads = fopen(argv[3], "wb");
    assert(payloads);
    exercise(AV_CODEC_ID_H264, argv[1]);
    exercise(AV_CODEC_ID_HEVC, argv[2]);
    for (int a = 4; a < argc; a++) {
        int n;
        Sample *samples = load(argv[a], &n);
        AVBSFContext *ctx = start(AV_CODEC_ID_H264, NULL, 0);
        size_t prior = outputs;
        for (int i = 0; i < n; i++) {
            send_input(ctx, samples + i, 3 * i - 6, AV_NOPTS_VALUE, 3, AV_NOPTS_VALUE);
            assert(receive(ctx) == AVERROR(EAGAIN));
        }
        finish(ctx);
        assert(outputs > prior);
        av_bsf_free(&ctx);
        for (int i = 0; i < n; i++)
            free(samples[i].data);
        free(samples);
    }
    assert(missing_pts && missing_dts && specified_pts && released == inputs);
    printf("inputs=%zu outputs=%zu released=%zu encoder_pts=%zu missing_pts=%zu "
           "missing_dts=%zu refused=%u flushes=%u\n", inputs, outputs, released,
           specified_pts, missing_pts, missing_dts, refused, flushes);
    free(sent);
    return fclose(payloads) != 0;
}
