/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <errno.h>
#include <stdio.h>
#include <string.h>

#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

static unsigned accepted, packets, refused, short_headers;

static void hex(const uint8_t *data, size_t count)
{
    for (size_t i = 0; i < count; ++i)
        printf("%02x", data[i]);
    putchar('\n');
}

static AVBSFContext *open_filter(const char *name, enum AVCodecID codec, int extra)
{
    AVBSFContext *ctx = NULL;
    const AVBitStreamFilter *filter = av_bsf_get_by_name(name);
    assert(filter && !av_bsf_alloc(filter, &ctx));
    ctx->par_in->codec_type = AVMEDIA_TYPE_AUDIO;
    ctx->par_in->codec_id = codec;
    ctx->par_in->sample_rate = 48000;
    ctx->time_base_in = (AVRational){1, 90000};
    if (extra) {
        ctx->par_in->extradata = av_mallocz(extra + AV_INPUT_BUFFER_PADDING_SIZE);
        assert(ctx->par_in->extradata);
        ctx->par_in->extradata_size = extra;
        for (int i = 0; i < extra; ++i)
            ctx->par_in->extradata[i] = 91 + i * 17;
    }
    return ctx;
}

static void released(void *opaque, uint8_t *data)
{
    ++*(int *)opaque;
    av_free(data);
}

static AVBufferRef *new_buffer(size_t capacity, int *releases)
{
    uint8_t *base = av_malloc(capacity);
    assert(base);
    memset(base, 0xcd, capacity);
    AVBufferRef *ref = av_buffer_create(base, capacity, released, releases, 0);
    assert(ref);
    return ref;
}

/* Leave bytes after the input dirty so zero padding is observable even when
 * the entire MP2 frame fits in the existing uniquely owned buffer. */
static void packet_case(AVBSFContext *ctx, int size, int spare, int shared, int deny_growth)
{
    const int offset = 7;
    int releases = 0, props_released = 0;
    AVPacket *in = av_packet_alloc(), *out = av_packet_alloc();
    assert(in && out);
    AVBufferRef *held = NULL;
    if (size) {
        in->buf = new_buffer(offset + size + spare + AV_INPUT_BUFFER_PADDING_SIZE, &releases);
        in->data = in->buf->data + offset;
        in->size = size;
        for (int i = 0; i < size; ++i)
            in->data[i] = (uint8_t)(i * 57 + 23);
        memset(in->data + size, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        if (shared) {
            held = av_buffer_ref(in->buf);
            assert(held);
        }
    }
    unsigned id = ++accepted;
    in->opaque = &props_released;
    in->opaque_ref = new_buffer(3, &props_released);
    uint8_t *side = av_packet_new_side_data(in, AV_PKT_DATA_STRINGS_METADATA, 4);
    assert(side);
    memcpy(side, "k\0v", 4);
    in->flags = AV_PKT_FLAG_KEY | AV_PKT_FLAG_DISCARD;
    in->pts = -(int64_t)id;
    in->dts = -(int64_t)id - 7;
    in->duration = id + 9;
    in->pos = id + 49;
    in->stream_index = 3;
    in->time_base = (AVRational){1, 128};
    assert(!av_bsf_send_packet(ctx, in));
    assert(!in->buf && !in->data && !in->side_data_elems && !in->opaque_ref);
    if (deny_growth)
        av_max_alloc(1);
    int ret = av_bsf_receive_packet(ctx, out);
    av_max_alloc(SIZE_MAX);
    printf("packet %s %d %d %d ret=%d releases=%d/%d\n",
           ctx->filter->name, size, spare, shared, ret, releases, props_released);
    if (deny_growth) {
        assert(ret == AVERROR(ENOMEM) && props_released == 1);
        assert(!out->buf && !out->data && !out->side_data_elems && !out->opaque_ref);
        ++refused;
    } else {
        int length = ctx->par_out->codec_id == AV_CODEC_ID_MP2 && size < 1044 ? 1044 : size;
        assert(!ret && out->size == length);
        assert(out->pts == -(int64_t)id && out->dts == -(int64_t)id - 7);
        assert(out->flags == (AV_PKT_FLAG_KEY | AV_PKT_FLAG_DISCARD));
        assert(out->stream_index == 3 && out->duration == id + 9 && out->pos == id + 49);
        assert(out->time_base.num == 1 && out->time_base.den == 128);
        assert(out->opaque == &props_released && out->opaque_ref->data[0] == 0xcd);
        assert(out->side_data_elems == 1 && out->side_data[0].data == side);
        assert(out->side_data[0].type == AV_PKT_DATA_STRINGS_METADATA);
        assert(out->side_data[0].size == 4 && !memcmp(side, "k\0v", 4));
        if (held) {
            int same = out->buf->buffer == held->buffer;
            assert(same == (size == length));
            assert(held->data[offset] == 23);
        }
        for (int i = 0; i < length; ++i)
            assert(out->data[i] == (i < size ? (uint8_t)(i * 57 + 23) : 0));
        printf("output %d offset=%td refs=%d\n", length,
               out->data - out->buf->data, av_buffer_get_ref_count(out->buf));
        hex(out->data, out->size);
        ++packets;
    }
    av_packet_unref(out);
    av_buffer_unref(&held);
    assert(releases == !!size && props_released == 1);
    assert(av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
    av_packet_free(&out);
    av_packet_free(&in);
}

static void drain(AVBSFContext *ctx)
{
    AVPacket *out = av_packet_alloc();
    assert(out && !av_bsf_send_packet(ctx, NULL));
    assert(av_bsf_receive_packet(ctx, out) == AVERROR_EOF);
    av_bsf_flush(ctx);
    assert(av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
    av_packet_free(&out);
}

static void ahx(void)
{
    AVBSFContext *ctx = open_filter("ahx_to_mp2", AV_CODEC_ID_AHX, 5);
    assert(!av_bsf_init(ctx));
    assert(ctx->par_out->codec_id == AV_CODEC_ID_MP2 && ctx->par_in->codec_id == AV_CODEC_ID_AHX);
    assert(!memcmp(ctx->par_out->extradata, ctx->par_in->extradata, 5));
    assert(ctx->par_out->sample_rate == 48000 && ctx->time_base_out.den == 90000);
    int sizes[] = {0, 1, 979, 1043, 1044, 1045, 1801};
    for (size_t i = 0; i < sizeof(sizes) / sizeof(*sizes); ++i) {
        packet_case(ctx, sizes[i], 0, 0, 0);
        if (sizes[i]) {
            packet_case(ctx, sizes[i], 1100, 0, 0);
            packet_case(ctx, sizes[i], 1100, 1, 0);
        }
    }
    packet_case(ctx, 13, 0, 0, 1);
    packet_case(ctx, 23, 1100, 1, 1);
    drain(ctx);
    packet_case(ctx, 11, 0, 0, 0);
    av_bsf_free(&ctx);
}

static void opus(void)
{
    const int gains[] = {0, -32768, -257, -1, 1, 256, 32767};
    for (int n = 0; n < 19; ++n) {
        AVBSFContext *ctx = open_filter("opus_metadata", AV_CODEC_ID_OPUS, n);
        int ret = av_bsf_init(ctx);
        printf("opus short %d ret=%d\n", n, ret);
        assert(ret == AVERROR_INVALIDDATA);
        if (n)
            assert(!memcmp(ctx->par_out->extradata, ctx->par_in->extradata, n));
        ++short_headers;
        av_bsf_free(&ctx);
    }
    for (size_t i = 0; i < sizeof(gains) / sizeof(*gains); ++i) {
        int n = i & 1 ? 41 : 19;
        AVBSFContext *ctx = open_filter("opus_metadata", AV_CODEC_ID_OPUS, n);
        if (i)
            assert(!av_opt_set_int(ctx->priv_data, "gain", gains[i], 0));
        assert(!av_bsf_init(ctx));
        assert(ctx->par_out->extradata_size == n && ctx->par_out->codec_id == AV_CODEC_ID_OPUS);
        uint16_t gain = (uint16_t)gains[i];
        for (int j = 0; j < n; ++j) {
            uint8_t original = 91 + j * 17;
            uint8_t expected = j == 16 ? gain : j == 17 ? gain >> 8 : original;
            assert(ctx->par_in->extradata[j] == original && ctx->par_out->extradata[j] == expected);
        }
        printf("opus gain %d ", gains[i]);
        hex(ctx->par_out->extradata, n);
        packet_case(ctx, 0, 0, 0, 0);
        packet_case(ctx, 113, 0, 1, 0);
        drain(ctx);
        packet_case(ctx, 1, 0, 0, 0);
        av_bsf_free(&ctx);
    }
}

int main(int argc, char **argv)
{
    if (argc == 1) {
        ahx();
        opus();
    } else if (argc == 2 && !strcmp(argv[1], "ahx_to_mp2")) {
        ahx();
    } else if (argc == 2 && !strcmp(argv[1], "opus_metadata")) {
        opus();
    } else {
        return 2;
    }
    printf("%u input packets, %u outputs, %u allocation refusals, %u short headers\n",
           accepted, packets, refused, short_headers);
    return 0;
}
