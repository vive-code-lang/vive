/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "libavcodec/bsf.h"
#include "libavcodec/packet.h"
#include "libavutil/mem.h"
#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#ifdef CHECK_DIRECT_BOUNDS
#include "bsf_vive.h"
#endif

static void packet(AVBSFContext *ctx, int size, int max_alloc)
{
    const uint8_t key[] = {6,14,43,52,1,2,1,1,13,1,3,1,5,1,1,0,0x83};
    AVPacket *in = av_packet_alloc(), *out = av_packet_alloc();
    assert(in && out && av_new_packet(in, size + 1) == 0);
    ++in->data;
    --in->size;
    for (int i = 0; i < size; ++i) in->data[i] = i * 17u + size;
    in->pts = 705;
    in->dts = -4;
    in->duration = 19;
    in->pos = 31;
    in->stream_index = 2;
    in->flags = AV_PKT_FLAG_KEY | AV_PKT_FLAG_DISCARD;
    uint8_t *side = av_packet_new_side_data(in, AV_PKT_DATA_STRINGS_METADATA, 1024);
    in->opaque_ref = av_buffer_alloc(1);
    assert(side && in->opaque_ref);
    memset(side, 0xa7, 1024);
    uintptr_t side_address = (uintptr_t)side;
    AVBufferRef *source = av_buffer_ref(in->buf), *opaque = av_buffer_ref(in->opaque_ref);
    assert(source && opaque && av_bsf_send_packet(ctx, in) == 0 && !in->buf);
    av_max_alloc(max_alloc);
    int rc = av_bsf_receive_packet(ctx, out);
    av_max_alloc(INT_MAX);
    if (max_alloc == 1) {
        /* Failure to allocate the input shell keeps the queued packet. */
        assert(rc == AVERROR(ENOMEM) && !out->buf);
        rc = av_bsf_receive_packet(ctx, out);
    }
    if (max_alloc == 384) {
        assert(rc == AVERROR(ENOMEM) && !out->buf && !out->side_data && !out->opaque_ref);
    } else {
        assert(rc == 0 && out->size == size + 20 && out->buf->data != source->data);
        assert(!memcmp(out->data, key, sizeof(key)));
        assert(out->data[17] == (uint8_t)(size >> 16) && out->data[18] == (uint8_t)(size >> 8));
        assert(out->data[19] == (uint8_t)size && !memcmp(out->data + 20, source->data + 1, size));
        for (int i = 0; i < AV_INPUT_BUFFER_PADDING_SIZE; ++i) assert(!out->data[out->size + i]);
        assert(out->pts == 705 && out->dts == -4 && out->duration == 19 && out->pos == 31);
        assert(out->stream_index == 2 && out->flags == (AV_PKT_FLAG_KEY | AV_PKT_FLAG_DISCARD));
        assert(out->side_data_elems == 1 && out->side_data[0].size == 1024);
        assert((uintptr_t)out->side_data[0].data != side_address && out->side_data[0].data[1023] == 0xa7);
        assert(out->opaque_ref->data == opaque->data);
    }
    av_packet_unref(out);
    assert(av_buffer_get_ref_count(source) == 1 && av_buffer_get_ref_count(opaque) == 1);
    assert(av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
    av_buffer_unref(&source);
    av_buffer_unref(&opaque);
    av_packet_free(&in);
    av_packet_free(&out);
}

int main(void)
{
    static const int sizes[] = {0,1,2,3,4,7,8,15,16,255,256,65535,65536,0xfffffe,0xffffff,0x1000000,0x1000001};
    AVBSFContext *ctx;
    AVPacket *out = av_packet_alloc();
    assert(out && av_bsf_alloc(av_bsf_get_by_name("imxdump"), &ctx) == 0);
    ctx->par_in->codec_id = AV_CODEC_ID_MPEG2VIDEO;
    ctx->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    assert(av_bsf_init(ctx) == 0 && av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
    for (size_t i = 0; i < sizeof(sizes)/sizeof(*sizes); ++i) packet(ctx, sizes[i], INT_MAX);
    packet(ctx, 512, 384); /* Output data allocation fails. */
    packet(ctx, 32, 384);  /* Output succeeds, then the side data copy fails. */
    packet(ctx, 8, 1);
    assert(av_bsf_send_packet(ctx, NULL) == 0 && av_bsf_receive_packet(ctx, out) == AVERROR_EOF);
    av_bsf_flush(ctx);
    packet(ctx, 31, INT_MAX);
    av_packet_free(&out);
    av_bsf_free(&ctx);
#ifdef CHECK_DIRECT_BOUNDS
    uint8_t input[] = {1, 2}, dst[22], original[22];
    memset(dst, 0xc7, sizeof(dst));
    memcpy(original, dst, sizeof(dst));
    assert(!vive_bsf_imx_write(input, sizeof(input), dst, 19) && !memcmp(dst, original, sizeof(dst)));
    assert(!vive_bsf_imx_write(input, sizeof(input), dst, 21) && !memcmp(dst, original, sizeof(dst)));
#endif
    puts("imxdump: 17 packet sizes, three allocation failures, flush and reuse");
}
