/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static void number(int value)
{
    uint8_t bytes[4];
    AV_WL32(bytes, value);
    fwrite(bytes, 1, 4, stdout);
}

static int refuse_buffer;
static int get_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    return refuse_buffer ? AVERROR(ENOMEM) : avcodec_default_get_buffer2(ctx, frame, flags);
}

static int exercise(int channels, int width, int rate, int extra, int count)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_ADPCM_SANYO);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    const int codes = 1 << width;
    const int bytes = 4 * channels + (count * channels * width + 7) / 8;
    ctx->sample_rate = rate;
    ctx->bits_per_coded_sample = width;
    ctx->get_buffer2 = get_buffer;
    av_channel_layout_default(&ctx->ch_layout, channels);
    if (extra) {
        ctx->extradata = av_mallocz(extra + AV_INPUT_BUFFER_PADDING_SIZE);
        ctx->extradata_size = extra;
        AV_WL16(ctx->extradata, count);
    }
    int ret = avcodec_open2(ctx, codec, NULL);
    number(channels); number(width); number(rate); number(extra); number(count); number(ret);
    if (ret >= 0) {
        const int clipped[] = {INT16_MIN, INT16_MAX, -3, -1, 0, 1, 7, 1281};
        int good = 0;
        for (int k = 0; k < 2 * codes + 7; k++) {
            int size = bytes;
            if (k == 2 * codes) size = 1;
            if (k == 2 * codes + 1) size = 4 * channels - 1;
            if (k == 2 * codes + 2) size = 4 * channels + 1;
            if (k == 2 * codes + 3) size = bytes - 1;
            if (k == 2 * codes + 4) size = bytes + 3;
            if (k == 2 * codes + 6) avcodec_flush_buffers(ctx);
            if (av_new_packet(pkt, size) < 0) return 1;
            memset(pkt->data, 0, size);
            for (int ch = 0; ch < channels; ch++) {
                int start = 4 * ch;
                int initial = clipped[(k / codes + 2 * ch) % 8];
                if (k >= codes) initial = clipped[(k + ch) % 8];
                if (start + 2 <= size) AV_WL16(pkt->data + start, (ch ^ (k & 1)) ? 32011 : -31001);
                if (start + 4 <= size) AV_WL16(pkt->data + start + 2, initial);
            }
            for (int i = 0; i < count; i++) {
                for (int ch = 0; ch < channels; ch++) {
                    int code = (k + 17 * i + 9 * ch) & (codes - 1);
                    int bit = channels * 32 + (i * channels + ch) * width;
                    for (int j = 0; j < width && bit + j < size * 8; j++)
                        pkt->data[(bit + j) / 8] |= ((code >> j) & 1) << ((bit + j) % 8);
                }
            }
            pkt->pts = k;
            refuse_buffer = k == 2 * codes + 5;
            ret = avcodec_send_packet(ctx, pkt);
            number(size); number(ret);
            av_packet_unref(pkt);
            while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
                if (frame->nb_samples != count || frame->format != AV_SAMPLE_FMT_S16P ||
                    frame->sample_rate != rate) return 2;
                number(frame->nb_samples); number(frame->format); number(frame->sample_rate);
                for (int ch = 0; ch < channels; ch++)
                    fwrite(frame->extended_data[ch], sizeof(int16_t), count, stdout);
                good++;
                av_frame_unref(frame);
            }
            number(ret);
        }
        refuse_buffer = 0;
        if ((good != 0) != (extra == 2 && count > 0)) return 3;
    } else if (channels <= 2 && width >= 3 && width <= 5) {
        return 4;
    }
    av_packet_free(&pkt);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return 0;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    const int rates[] = {8000, 11025, 12000, 12347, 16000, 22050, 24000, 32000, 44100, 48000, 96000};
    for (int width = 3; width <= 5; width++)
        for (int ch = 1; ch <= 2; ch++) {
            for (int r = 0; r < sizeof(rates) / sizeof(*rates); r++)
                if (exercise(ch, width, rates[r], 2, 37)) return 1;
            for (int extra = 0; extra <= 3; extra++)
                if (exercise(ch, width, 8000, extra, extra == 2 ? 0 : 37)) return 2;
        }
    if (exercise(3, 4, 8000, 2, 37) || exercise(1, 2, 8000, 2, 37) ||
        exercise(1, 6, 8000, 2, 37)) return 3;
    return ferror(stdout) != 0;
}
