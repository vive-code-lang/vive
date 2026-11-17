/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/adx.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static const uint8_t original[36] = {
    0x80, 0, 0, 32, 3, 18, 4, 2, 0, 0, 0xac, 0x44, 0, 0, 0, 0, 1, 0xf4, 3,
    [30] = '(', 'c', ')', 'C', 'R', 'I'
};

static void number(int64_t n)
{
    uint8_t bytes[8];
    AV_WL64(bytes, n);
    fwrite(bytes, 1, sizeof(bytes), stdout);
}

static void group(uint8_t *buf, int channels, int seed)
{
    for (int i = 0; i < channels; i++) {
        AV_WB16(buf, (i * 193 + seed * 107) % 32768);
        for (int j = 2; j < 18; j++)
            buf[j] = seed + i * 77 + j * 149;
        buf += 18;
    }
}

static int feed(AVCodecContext *c, const uint8_t *src, int size, const uint8_t *side)
{
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    if (!pkt || !frame || av_new_packet(pkt, size) < 0)
        return -1;
    memcpy(pkt->data, src, size);
    if (side) {
        uint8_t *data = av_packet_new_side_data(pkt, AV_PKT_DATA_NEW_EXTRADATA, 36);
        if (!data)
            return -1;
        memcpy(data, side, 36);
    }
    int ret = avcodec_send_packet(c, pkt), samples = 0;
    number(ret);
    av_packet_free(&pkt);
    while ((ret = avcodec_receive_frame(c, frame)) == 0) {
        number(frame->nb_samples);
        number(frame->ch_layout.nb_channels);
        number(frame->sample_rate);
        samples += frame->nb_samples;
        for (int ch = 0; ch < frame->ch_layout.nb_channels; ch++)
            fwrite(frame->extended_data[ch], 2, frame->nb_samples, stdout);
        av_frame_unref(frame);
    }
    number(ret);
    av_frame_free(&frame);
    return samples;
}

static int refuse;

static int get_buffer(AVCodecContext *c, AVFrame *frame, int flags)
{
    if (refuse) {
        refuse = 0;
        return AVERROR(ENOMEM);
    }
    return avcodec_default_get_buffer2(c, frame, flags);
}

static int decode(int channels, int inband)
{
    const AVCodec *codec = avcodec_find_decoder_by_name("adpcm_adx");
    AVCodecContext *c = avcodec_alloc_context3(codec);
    uint8_t header[36], bytes[36 + 2 * 6 * 18];
    int width = channels * 18;
    memcpy(header, original, sizeof(header));
    header[7] = channels;
    if (!inband) {
        c->extradata = av_mallocz(sizeof(header) + AV_INPUT_BUFFER_PADDING_SIZE);
        memcpy(c->extradata, header, sizeof(header));
        c->extradata_size = sizeof(header);
    } else {
        c->sample_rate = 44100;
        av_channel_layout_default(&c->ch_layout, channels);
    }
    c->get_buffer2 = get_buffer;
    if (avcodec_open2(c, codec, NULL) < 0)
        return 1;
    int offset = inband ? 36 : 0;
    memcpy(bytes, header, offset);
    group(bytes + offset, channels, 15);
    group(bytes + offset + width, channels, 37);
    if (feed(c, bytes, offset + 2 * width, NULL) != 64)
        return 2;
    group(bytes, channels, 91);
    refuse = 1;
    if (feed(c, bytes, width, NULL) != 0)
        return 11;
    if (feed(c, bytes, width, NULL) != 32)
        return 3;
    if (feed(c, bytes, width - 1, NULL) != 0)
        return 4;
    group(bytes + width, channels, 220);
    bytes[width + (channels - 1) * 18] = 0x80;
    if (feed(c, bytes, 2 * width, NULL) != 32 || feed(c, bytes, width, NULL) != 0)
        return 5;
    /* An updated header resumes after the end marker, retaining predictor history. */
    AV_WB16(header + 16, 1024);
    if (feed(c, bytes, width, header) != 32)
        return 6;
    avcodec_flush_buffers(c);
    if (feed(c, bytes, width, NULL) != 32)
        return 7;
    bytes[0] = 0x80;
    if (feed(c, bytes, 4, NULL) != 0)
        return 8;
    header[30] = 'X';
    if (feed(c, bytes, width, header) != 0)
        return 9;
    avcodec_free_context(&c);
    return 0;
}

static int parser(int known, int step)
{
    AVCodecParserContext *p = av_parser_init(AV_CODEC_ID_ADPCM_ADX);
    AVCodecContext *c = avcodec_alloc_context3(NULL);
    uint8_t src[36 + 36 * 5 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    int size = known ? 0 : 36;
    if (!p || !c)
        return 1;
    if (known)
        av_channel_layout_default(&c->ch_layout, 2);
    else
        memcpy(src, original, 36);
    for (int i = 0; i < 5; i++) {
        group(src + size, 2, 31 + 15 * i);
        size += 36;
    }
    int frames = 0;
    for (int offset = 0; offset < size;) {
        uint8_t *data;
        int out, n = step < size - offset ? step : size - offset;
        int used = av_parser_parse2(p, c, &data, &out, src + offset, n,
                                    AV_NOPTS_VALUE, AV_NOPTS_VALUE, offset);
        if (used < 0 || (used == 0 && out == 0))
            return 2;
        number(used);
        number(out);
        if (out) {
            fwrite(data, 1, out, stdout);
            frames++;
        }
        offset += used;
    }
    av_parser_close(p);
    avcodec_free_context(&c);
    return frames != 5;
}

static int encode(int channels, int frames)
{
    const AVCodec *codec = avcodec_find_encoder_by_name("adpcm_adx");
    AVCodecContext *c = avcodec_alloc_context3(codec);
    AVFrame *f = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    c->sample_fmt = AV_SAMPLE_FMT_S16;
    c->sample_rate = 32000;
    c->time_base = (AVRational){1, c->sample_rate};
    av_channel_layout_default(&c->ch_layout, channels);
    if (avcodec_open2(c, codec, NULL) < 0)
        return 1;
    f->format = c->sample_fmt;
    f->sample_rate = c->sample_rate;
    f->nb_samples = c->frame_size;
    av_channel_layout_copy(&f->ch_layout, &c->ch_layout);
    if (av_frame_get_buffer(f, 0) < 0)
        return 2;
    int packets = 0;
    for (int n = 0; n <= frames; n++) {
        if (av_frame_make_writable(f) < 0)
            return 3;
        for (int i = 0; i < f->nb_samples * channels; i++)
            ((int16_t *)f->data[0])[i] = n == 0 ? 0 : (uint16_t)(i * 29147U + n * 185U);
        f->pts = n * f->nb_samples;
        int ret = avcodec_send_frame(c, n == frames ? NULL : f);
        if (ret < 0)
            return 4;
        while ((ret = avcodec_receive_packet(c, pkt)) == 0) {
            number(pkt->pts);
            number(pkt->duration);
            number(pkt->size);
            fwrite(pkt->data, 1, pkt->size, stdout);
            packets++;
            av_packet_unref(pkt);
        }
        number(ret);
    }
    av_packet_free(&pkt);
    av_frame_free(&f);
    avcodec_free_context(&c);
    return packets != frames + 1;
}

int main(void)
{
    for (int channels = 1; channels <= 6; channels++)
        for (int inband = 0; inband <= 1; inband++) {
            int ret = decode(channels, inband);
            if (ret) {
                fprintf(stderr, "decode %d channels, inband %d: %d\n", channels, inband, ret);
                return ret;
            }
        }
    const int splits[] = {1, 3, 7, 17, 36, 79, 216};
    for (int known = 0; known <= 1; known++)
        for (size_t i = 0; i < sizeof(splits) / sizeof(*splits); i++)
            if (parser(known, splits[i]))
                return 10;
    for (int channels = 1; channels <= 2; channels++)
        if (encode(channels, 0) || encode(channels, 4))
            return 12;
    const int rates[] = {1, 8000, 22050, 32000, 44100, 48000, 96000, 14913080};
    for (size_t r = 0; r < sizeof(rates) / sizeof(*rates); r++)
        for (int cutoff = 0; cutoff <= 65535; cutoff += 257) {
            int coeff[2];
            ff_adx_calculate_coeffs(cutoff, rates[r], COEFF_BITS, coeff);
            number(coeff[0]);
            number(coeff[1]);
        }
    return ferror(stdout) != 0;
}
