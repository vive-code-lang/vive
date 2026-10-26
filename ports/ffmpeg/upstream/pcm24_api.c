/* Exercise packet consumption and publication through the public decoder API. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/log.h"

static void decode(const AVCodec *codec, int channels, int size)
{
    int stride = 3 * channels, whole = size / stride;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    assert(ctx && frame && pkt);
    av_channel_layout_default(&ctx->ch_layout, channels);
    ctx->sample_rate = 8000;
    assert(avcodec_open2(ctx, codec, NULL) == 0);
    assert(av_new_packet(pkt, size + 1) == 0);
    ++pkt->data; /* Valid packed PCM can start at any byte address. */
    --pkt->size;
    pkt->pts = 17;
    for (int i = 0; i < size; ++i)
        pkt->data[i] = (uint8_t)(i * 107 + 137);

    int sent = avcodec_send_packet(ctx, pkt);
    int received = avcodec_receive_frame(ctx, frame), tail = received;
    if (whole) {
        assert(sent == 0 && received == 0 && frame->pts == 17);
        assert(frame->nb_samples == whole && frame->ch_layout.nb_channels == channels);
        assert(frame->format == AV_SAMPLE_FMT_S32 && ctx->bits_per_raw_sample == 24);
        for (int i = 0; i < whole * channels; ++i) {
            const uint8_t *p = pkt->data + 3 * i;
            uint32_t want = (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8;
            uint32_t got;
            memcpy(&got, frame->data[0] + 4 * i, sizeof(got));
            assert(got == want);
        }
        tail = avcodec_receive_frame(ctx, frame);
        assert(tail == (size % stride ? AVERROR_INVALIDDATA : AVERROR(EAGAIN)));
    } else {
        assert(sent == AVERROR_INVALIDDATA && received == AVERROR(EAGAIN));
    }
    printf("%d %d %d %d %d %d\n", channels, size, sent, received, whole, tail);
    av_packet_free(&pkt);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
}

int main(void)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_PCM_S24BE);
    const int layouts[] = {1, 2, 6};
    assert(codec);
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 0; i < 3; ++i)
        for (int size = 1; size <= 6 * layouts[i] + 1; ++size)
            decode(codec, layouts[i], size);
    return 0;
}
