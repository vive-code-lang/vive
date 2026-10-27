/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/buffer.h"
#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>

static AVBSFContext *open_filter(const char *name, enum AVCodecID id)
{
    const AVBitStreamFilter *filter = av_bsf_get_by_name(name);
    assert(filter && filter->codec_ids[0] == id && filter->codec_ids[1] == AV_CODEC_ID_NONE && !filter->priv_class);
    AVBSFContext *ctx;
    assert(!av_bsf_alloc(filter, &ctx));
    ctx->par_in->codec_type = AVMEDIA_TYPE_AUDIO;
    ctx->par_in->codec_id = AV_CODEC_ID_AAC;
    assert(av_bsf_init(ctx) == AVERROR(EINVAL));
    ctx->par_in->codec_id = id;
    assert(!av_bsf_init(ctx));
    return ctx;
}

static void field(uint8_t *bytes, int *bit, int width, unsigned val)
{
    for (int n = width - 1; n >= 0; n--, (*bit)++)
        if ((val >> n) & 1) bytes[*bit / 8] |= 128 >> (*bit % 8);
}

static void eac3_frame(uint8_t *p, int dependent, unsigned map)
{
    int pos = 0;
    memset(p, 0, 32);
    field(p, &pos, 16, 0x0b77);
    field(p, &pos, 2, dependent);
    field(p, &pos, 3, 0);
    field(p, &pos, 11, 15);
    field(p, &pos, 2, 0);
    field(p, &pos, 2, 3);
    field(p, &pos, 3, 2);
    field(p, &pos, 1, 0);
    field(p, &pos, 5, 16);
    field(p, &pos, 5, 27);
    field(p, &pos, 1, 0);
    if (dependent) {
        field(p, &pos, 1, 1);
        field(p, &pos, 16, map);
    }
}

static void transfer(AVBSFContext *ctx, AVBufferRef *backing, AVPacket *in, AVPacket *out,
                     int n, int expected, int skip, int used)
{
    in->buf = av_buffer_ref(backing);
    in->data = backing->data;
    in->size = n;
    in->pts = 998;
    assert(!av_bsf_send_packet(ctx, in) && !in->buf);
    assert(av_bsf_receive_packet(ctx, out) == expected);
    if (!expected) {
        assert(out->buf && out->buf->data == backing->data && out->data == backing->data + skip);
        assert(out->size == used && out->pts == 998);
    } else {
        assert(!out->buf && !out->data && !out->size);
    }
    av_packet_unref(out);
    assert(av_buffer_get_ref_count(backing) == 1);
}

int main(void)
{
    AVPacket *in = av_packet_alloc(), *out = av_packet_alloc();
    AVBufferRef *backing = av_buffer_allocz(16392 + AV_INPUT_BUFFER_PADDING_SIZE);
    AVBSFContext *dts = open_filter("dca_core", AV_CODEC_ID_DTS);
    AVBSFContext *eac = open_filter("eac3_core", AV_CODEC_ID_EAC3);
    assert(in && out && backing);
    uint8_t *p = backing->data;
    memcpy(p, "\x7f\xfe\x80\x01", 4);
    for (unsigned size = 1; size <= 16384; size++) {
        unsigned raw = ((size - 1) << 4) | 11;
        p[5] = raw >> 16; p[6] = raw >> 8; p[7] = raw;
        transfer(dts, backing, in, out, 16392, 0, 0, size);
    }
    eac3_frame(p + 32, 0, 0);
    int valid = 0;
    const int speakers[] = {1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 1, 2, 1, 1};
    for (unsigned map = 0; map < 65536; map++) {
        eac3_frame(p, 1, map);
        int count = 0;
        for (int i = 0; i < 16; i++) count += speakers[i] * ((map >> (15 - i)) & 1);
        valid += count <= 16;
        transfer(eac, backing, in, out, 64, count <= 16 ? 0 : AVERROR_INVALIDDATA, 32, 32);
    }
    const int limit = (INT_MAX - AV_INPUT_BUFFER_PADDING_SIZE * 8 + 7) / 8;
    AVBufferRef *large = av_buffer_alloc((size_t)limit + 1 + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(large);
    memset(large->data, 0, 32 + AV_INPUT_BUFFER_PADDING_SIZE);
    eac3_frame(large->data, 0, 0);
    memset(large->data + limit - 1, 0, AV_INPUT_BUFFER_PADDING_SIZE + 2);
    transfer(eac, large, in, out, limit - 1, 0, 0, 32);
    transfer(eac, large, in, out, limit, AVERROR_INVALIDDATA, 0, 0);
    transfer(eac, large, in, out, limit + 1, AVERROR_INVALIDDATA, 0, 0);
    av_buffer_unref(&large);
    printf("DTS field sizes 16384; E-AC-3 dependent maps 65536 (%d accepted); AVPacket size limit %d\n", valid, limit);
    av_bsf_free(&dts);
    av_bsf_free(&eac);
    av_packet_free(&in);
    av_packet_free(&out);
    av_buffer_unref(&backing);
    return 0;
}
