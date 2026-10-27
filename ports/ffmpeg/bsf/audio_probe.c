/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/buffer.h"
#include "libavutil/mem.h"
#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>

static void released(void *count, uint8_t *data)
{
    ++*(int *)count;
    av_free(data);
}

static AVBufferRef *buffer(size_t n, int *releases)
{
    uint8_t *data = av_mallocz(n);
    assert(data);
    AVBufferRef *ref = av_buffer_create(data, n, released, releases, 0);
    assert(ref);
    return ref;
}

static void hex(const uint8_t *data, size_t size)
{
    if (!size) putchar('-');
    for (size_t i = 0; i < size; i++) printf("%02x", data[i]);
}

static size_t decode(const char *s, uint8_t *out)
{
    size_t size = strlen(s) / 2;
    for (size_t i = 0; i < size; i++) {
        unsigned byte;
        assert(sscanf(s + i * 2, "%2x", &byte) == 1);
        out[i] = byte;
    }
    return size;
}

static void packet(AVBSFContext *ctx, AVPacket *in, AVPacket *out, const char *s,
                   unsigned deny, unsigned replace)
{
    int payload_frees = 0, opaque_frees = 0;
    size_t size = strlen(s) / 2;
    in->buf = buffer(size + 1 + AV_INPUT_BUFFER_PADDING_SIZE, &payload_frees);
    in->data = in->buf->data + 1;
    in->size = size;
    decode(s, in->data);
    in->pts = 907; in->dts = -37; in->duration = 1024; in->pos = 239;
    in->flags = AV_PKT_FLAG_DISCARD;
    in->opaque_ref = buffer(1, &opaque_frees);
    *in->opaque_ref->data = 78;
    uint8_t *meta = av_packet_new_side_data(in, AV_PKT_DATA_STRINGS_METADATA, 3);
    assert(meta);
    memcpy(meta, "k\0v", 3);
    if (replace) {
        uint8_t *old = av_packet_new_side_data(in, AV_PKT_DATA_NEW_EXTRADATA, 1);
        assert(old);
        *old = 0x5a;
    }
    AVBufferRef *held = av_buffer_ref(in->buf);
    assert(held && av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
    assert(av_bsf_send_packet(ctx, in) == 0 && !in->buf);
    if (deny) av_max_alloc(1);
    int rc = av_bsf_receive_packet(ctx, out);
    if (deny) av_max_alloc(INT_MAX);
    printf("P %d ", rc);
    if (rc == 0) {
        size_t n;
        assert(out->buf && out->buf->data == held->data);
        assert(out->pts == 907 && out->dts == -37 && out->duration == 1024 && out->pos == 239);
        assert(out->flags == AV_PKT_FLAG_DISCARD && *out->opaque_ref->data == 78);
        meta = av_packet_get_side_data(out, AV_PKT_DATA_STRINGS_METADATA, &n);
        assert(meta && n == 3 && !memcmp(meta, "k\0v", 3));
        ptrdiff_t offset = out->data - (held->data + 1);
        assert(offset >= 0 && (size_t)offset <= size && out->size >= 0 && (size_t)out->size <= size - (size_t)offset);
        printf("%td ", offset);
        hex(out->data, out->size);
        putchar(' ');
        const uint8_t *side = av_packet_get_side_data(out, AV_PKT_DATA_NEW_EXTRADATA, &n);
        hex(side, side ? n : 0);
    } else {
        assert(!out->buf && !out->opaque_ref && !out->side_data_elems);
        printf("- - -");
    }
    av_packet_unref(out);
    av_buffer_unref(&held);
    assert(payload_frees == 1 && opaque_frees == 1);
    assert(av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
    putchar('\n');
}

int main(int argc, char **argv)
{
    const char *name = argc > 1 ? argv[1] : "aac_adtstoasc";
    enum AVCodecID id = !strcmp(name, "dca_core") ? AV_CODEC_ID_DTS :
                        !strcmp(name, "eac3_core") ? AV_CODEC_ID_EAC3 : AV_CODEC_ID_AAC;
    AVBSFContext *ctx = NULL;
    AVPacket *in = av_packet_alloc(), *out = av_packet_alloc();
    char op[2], data[32784];
    unsigned deny, replace;
    assert(in && out);
    while (scanf("%1s", op) == 1) {
        if (*op == 'I') {
            av_bsf_free(&ctx);
            assert(scanf("%32783s", data) == 1);
            assert(av_bsf_alloc(av_bsf_get_by_name(name), &ctx) == 0);
            ctx->par_in->codec_type = AVMEDIA_TYPE_AUDIO;
            ctx->par_in->codec_id = id;
            ctx->time_base_in = (AVRational){1, 48000};
            if (strcmp(data, "-")) {
                size_t n = strlen(data)/2;
                ctx->par_in->extradata = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
                assert(ctx->par_in->extradata);
                ctx->par_in->extradata_size = decode(data, ctx->par_in->extradata);
            }
            printf("I %d\n", av_bsf_init(ctx));
        } else if (*op == 'P') {
            assert(scanf("%32783s %u %u", data, &deny, &replace) == 3);
            packet(ctx, in, out, data, deny, replace);
        } else if (*op == 'E') {
            assert(!av_bsf_send_packet(ctx, NULL) && av_bsf_receive_packet(ctx, out) == AVERROR_EOF);
            puts("E");
        } else {
            assert(*op == 'F');
            av_bsf_flush(ctx);
            puts("F");
        }
    }
    av_bsf_free(&ctx);
    av_packet_free(&in);
    av_packet_free(&out);
    return 0;
}
