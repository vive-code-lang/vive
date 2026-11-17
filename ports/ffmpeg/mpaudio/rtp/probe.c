/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavcodec/avcodec.h"
#ifdef MPA_RTP_PUBLIC_ONLY
#include "libavutil/intreadwrite.h"
#include "rtpdec_formats.h"
static int calls, closes, errors, warnings, failures[6];
static void event(int id) { (void)id; }
#else
#include "rtp_mpa_under_test.c"
#undef av_new_packet
#undef av_malloc
#undef avio_open_dyn_buf
#undef ff_rtp_finalize_packet
#undef avio_write
#undef ffio_free_dyn_buf
#undef av_freep
#undef av_free
#undef av_packet_unref
#endif

static const RTPDynamicProtocolHandler *handler;
static AVFormatContext *fmt;
static AVPacket *packet;
#ifndef MPA_RTP_PUBLIC_ONLY
static PayloadContext data;
#endif
static int64_t public_bytes;
static void number(int64_t n) { fwrite(&n, sizeof(n), 1, stdout); }
static void bytes(const uint8_t *p, int n)
{
    number(n);
    if (p && n > 0) fwrite(p, 1, n, stdout);
}
static void logger(void *ctx, int level, const char *message, va_list args)
{
    if (level > AV_LOG_WARNING) return;
    char buf[512];
    int n = vsnprintf(buf, sizeof buf, message, args);
    av_assert0(n >= 0 && n < sizeof buf);
    if (level == AV_LOG_PANIC) fputs(buf, stderr);
    event('L'); number(level); bytes((uint8_t *)buf, n);
#ifndef MPA_RTP_PUBLIC_ONLY
    if (observing) {
        number(data.adu_size); number(data.cur_size); number(data.timestamp);
        number(data.split_buf_size); number(data.split_pos); number(!!data.split_buf);
        number(!!data.fragment); number(packet->size); number(!!packet->buf);
    }
#endif
    if (level <= AV_LOG_ERROR) errors++; else warnings++;
}
static void packet_state(const AVPacket *p)
{
    number(p->stream_index); number(p->pts); number(p->dts); number(p->duration);
    number(p->flags); number(!!p->buf); number(!!p->data);
    bytes(p->data, p->size);
}
#ifndef MPA_RTP_PUBLIC_ONLY
static AVStream *stream;
static void state(void)
{
    uint8_t *buf;
    int len = avio_get_dyn_buf(data.fragment, &buf);
    number(data.adu_size); number(data.cur_size); number(data.timestamp);
    number(data.split_pos); number(data.split_buf_size); number(data.split_pkts);
    number(!!data.split_buf);
    if (data.split_buf) bytes(data.split_buf, data.split_buf_size);
    number(!!data.fragment);
    if (data.fragment) { number(data.fragment->error); bytes(buf, len); }
}
static int send_payload(const uint8_t *p, int len, uint32_t stamp, int fail)
{
    fault = fail > 0 ? fail : 0;
    uint32_t saved = stamp;
    av_packet_unref(packet);
    packet->pts = 702; packet->stream_index = 13;
    int ret = handler->parse_packet(fmt, &data, stream, packet, fail < 0 ? NULL : &stamp, p, len,
                                    (uint16_t)(calls * 7919), (calls << 1) & 3);
    av_assert0(!fault && stamp == saved);
    calls++; number(ret); packet_state(packet); state();
    return ret;
}
static void finish(void)
{
    handler->close(&data);
    av_assert0(!data.fragment);
    memset(&data, 0, sizeof data);
    closes++;
}
static uint8_t wire[17000];
static int adu(int size, int wide, int cont, int count, uint32_t stamp, int fail)
{
    wire[0] = (cont << 7) | (wide ? 0x40 | (size >> 8) : size);
    if (wide) wire[1] = size;
    return send_payload(wire, (wide ? 2 : 1) + count, stamp, fail);
}
static void direct(void)
{
    const uint32_t t = 0xf1234567;
    static const uint8_t many[] = { 1, 'a', 0x40, 2, 'b', 'c', 1, 'd' };
    static const uint8_t bad[][5] = {
        {1, 'a', 0x80, 0, 0}, {1, 'a', 0x40, 3, 0}, {1, 'a', 0x40, 0, 0},
    };
    for (int i = 0; i < sizeof wire; i++) wire[i] = i * 37 + 17;
    av_assert0(send_payload(wire, -3, t, 0) == AVERROR_INVALIDDATA);
    av_assert0(send_payload(wire, 0, t, 0) == AVERROR_INVALIDDATA);
    av_assert0(send_payload(NULL, 0, t, 0) == AVERROR_INVALIDDATA);
    for (int i = 0; i < 256; i++) {
        wire[0] = i;
        av_assert0(send_payload(wire, 1, t, 0) == AVERROR_INVALIDDATA);
    }
    /* Every 14-bit size and C bit, both length forms, short/exact/overlong bodies. */
    for (int size = 0; size < 16384; size++) {
        adu(size, 1, 0, 0, t, 0);
        adu(size, 1, 1, 0, t, 0);
        finish();
    }
    for (int wide = 0; wide <= 1; wide++)
        for (int size = 0; size < 64; size++)
            for (int actual = 0; actual <= 65; actual++) {
                adu(size, wide, 0, actual, t, 0);
                adu(size, wide, 1, actual, t, 0);
                finish();
            }
    for (int i = 0; i < 3; i++) {
        av_assert0(send_payload(bad[i], i == 2 ? 3 : 5, t, 0) == 1);
        av_assert0(send_payload(NULL, 0, t, 0) == AVERROR_INVALIDDATA);
        finish();
    }
    av_assert0(send_payload(many,sizeof many,t,1) == AVERROR(ENOMEM));
    av_assert0(send_payload(many,sizeof many,t,2) == AVERROR(ENOMEM));
    av_assert0(send_payload(many,sizeof many,t,0) == 1);
    av_assert0(send_payload(NULL,0,t,1) == AVERROR(ENOMEM));
    av_assert0(send_payload(NULL,0,t,0) == 1);
    av_assert0(send_payload(NULL,0,t,0) == 0);
    /* Only starts and matching continuations read the timestamp pointer. */
    av_assert0(send_payload(wire,0,t,-1) == AVERROR_INVALIDDATA);
    av_assert0(send_payload(many,sizeof many,t,-1) == 1);
    av_assert0(send_payload(NULL,0,t,-1) == 1);
    av_assert0(send_payload(NULL,0,t,-1) == 0);
    av_assert0(adu(5,0,1,2,t,-1) == AVERROR(EAGAIN));
    av_assert0(adu(7,0,0,2,t,0) == AVERROR(EAGAIN));
    av_assert0(adu(8,0,1,2,t,-1) == AVERROR_INVALIDDATA);
    /* A new aggregate overwrites an undrained split pointer upstream. */
    av_assert0(send_payload(many,sizeof many,t,0) == 1);
    uint8_t *overwritten = data.split_buf;
    av_assert0(send_payload(many+2,sizeof many-2,t,0) == 1);
    av_free(overwritten);
    av_assert0(send_payload(NULL,0,t,0) == 0);
    av_assert0(adu(5,0,0,1,t,0) == AVERROR(EAGAIN));
    av_assert0(adu(6,0,0,1,t,3) == AVERROR(ENOMEM));
    av_assert0(adu(6,0,1,5,t,0) == AVERROR(EAGAIN));
    av_assert0(adu(7,1,0,2,t,0) == AVERROR(EAGAIN));
    av_assert0(adu(7,1,1,3,t+1,0) == AVERROR_INVALIDDATA);
    av_assert0(adu(7,1,0,2,t,0) == AVERROR(EAGAIN));
    av_assert0(adu(8,0,1,6,t,0) == AVERROR_INVALIDDATA);
    av_assert0(adu(7,1,0,2,t,0) == AVERROR(EAGAIN));
    av_assert0(send_payload(many,sizeof many,t+1,0) == 1);
    av_assert0(send_payload(NULL,0,0,0) == 1);
    av_assert0(adu(7,0,1,1,t,0) == AVERROR(EAGAIN));
    av_assert0(adu(7,1,1,7,t,0) == 0 && packet->size == 10);
    av_assert0(send_payload(NULL,0,0,0) == 0);
    av_assert0(adu(16383,1,0,8000,t,0) == AVERROR(EAGAIN));
    av_assert0(adu(16383,1,1,8383,t,0) == 0 && packet->size == 16383);
    av_assert0(adu(10,1,0,5,t,0) == AVERROR(EAGAIN));
    av_assert0(adu(10,1,1,5,t,4) == AVERROR(ENOMEM));
    av_assert0(adu(16383,1,0,3000,t,5) == AVERROR(EAGAIN));
    adu(16383,1,1,13400,t,0);
    av_assert0(adu(10,1,0,2,t,0) == AVERROR(EAGAIN));
    av_assert0(send_payload(many,sizeof many,t,0) == 1);
    finish();
}

#endif
static uint8_t public_adu[16383];

static int sdp_read(void *opaque, uint8_t *buf, int cap)
{
    static const char sdp[] =
        "v=0\r\no=- 1 1 IN IP4 127.0.0.1\r\ns=RTP ADU\r\n"
        "c=IN IP4 127.0.0.1\r\nt=0 0\r\nm=audio 4000 RTP/AVP 96\r\n"
        "a=rtpmap:96 mpa-robust/90000\r\n";
    int *at = opaque, len = FFMIN(cap, (int)sizeof(sdp) - 1 - *at);
    if (!len) return AVERROR_EOF;
    memcpy(buf, sdp + *at, len);
    *at += len;
    return len;
}
static int next_record(FILE *f, uint8_t *buf, int cap)
{
    uint8_t length[2];
    if (!fread(length, 1, 2, f)) return AVERROR_EOF;
    int n = AV_RB16(length);
    av_assert0(n <= cap && fread(buf, 1, n, f) == n);
    return n;
}
static int rtp_read(void *opaque, uint8_t *buf, int cap) { return next_record(opaque, buf, cap); }
static void close_io(AVIOContext **io)
{
    av_freep(&(*io)->buffer);
    avio_context_free(io);
}
static int64_t pcm_bytes;
static int frames;
static void receive_audio(AVCodecContext *dec, AVFrame *frame)
{
    int ret;
    while ((ret = avcodec_receive_frame(dec, frame)) == 0) {
        int ch = frame->ch_layout.nb_channels;
        int planes = av_sample_fmt_is_planar(frame->format) ? ch : 1;
        int size = frame->nb_samples * av_get_bytes_per_sample(frame->format) * ch / planes;
        number(frame->format); number(frame->sample_rate); number(ch); number(frame->nb_samples);
        for (int i = 0; i < planes; i++) bytes(frame->extended_data[i], size);
        pcm_bytes += size * planes;
        frames++;
        av_frame_unref(frame);
    }
    av_assert0(ret == AVERROR(EAGAIN) || ret == AVERROR_EOF);
}
static void public_sdp(const char *rtp_path, const char *expected_path, const char *decoder, int raw)
{
    int at = 0;
    AVDictionary *opt = NULL;
    AVIOContext *header = avio_alloc_context(av_malloc(4096), 4096, 0, &at, sdp_read, NULL, NULL);
    FILE *wire_file = fopen(rtp_path, "rb"), *original = fopen(expected_path, "rb");
    av_assert0(header && wire_file && original);
    AVIOContext *rtp = avio_alloc_context(av_malloc(65536), 65536, 0, wire_file, rtp_read, NULL, NULL);
    fmt->pb = header;
    if (raw) fmt->flags |= AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
    fmt->max_delay = 0;
    av_dict_set(&opt, "sdp_flags", "custom_io", 0);
    av_assert0(avformat_open_input(&fmt, NULL, av_find_input_format("sdp"), &opt) == 0);
    av_dict_free(&opt);
    av_assert0(fmt->nb_streams == 1 && fmt->streams[0]->codecpar->codec_id == AV_CODEC_ID_MP3ADU);
    fmt->pb = rtp;
    close_io(&header);
    const AVCodec *codec = avcodec_find_decoder_by_name(decoder);
    AVCodecContext *dec = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    av_assert0(codec && dec && frame && avcodec_open2(dec, codec, NULL) == 0);
    int ret;
    while ((ret = av_read_frame(fmt, packet)) >= 0) {
        int n = next_record(original, public_adu, sizeof public_adu);
        av_assert0(n == packet->size && !memcmp(public_adu, packet->data, n));
        packet_state(packet);
        public_bytes += n;
        calls++;
        av_assert0(avcodec_send_packet(dec, packet) == 0);
        receive_audio(dec, frame);
        av_packet_unref(packet);
    }
    av_assert0(ret == AVERROR_EOF && fgetc(original) == EOF && calls > 0);
    av_assert0(avcodec_send_packet(dec, NULL) == 0);
    receive_audio(dec, frame);
    av_assert0(frames == calls && pcm_bytes > 0);
    av_frame_free(&frame);
    avcodec_free_context(&dec);
    avformat_close_input(&fmt);
    close_io(&rtp);
    fclose(wire_file);
    fclose(original);
}
int main(int argc, char **argv)
{
    av_log_set_callback(logger);
    handler = ff_rtp_handler_find_by_name("MpA-rObUsT", AVMEDIA_TYPE_AUDIO);
    av_assert0(handler == &ff_mpeg_audio_robust_dynamic_handler &&
               handler->codec_id == AV_CODEC_ID_MP3ADU &&
               handler->need_parsing == AVSTREAM_PARSE_HEADERS);
    fmt = avformat_alloc_context();
    packet = av_packet_alloc();
#ifndef MPA_RTP_PUBLIC_ONLY
    observing = 1;
    if (argc == 1) {
        av_assert0(handler->priv_data_size == sizeof data);
        avformat_new_stream(fmt,NULL);
        stream = avformat_new_stream(fmt,NULL);
        direct();
        avformat_free_context(fmt);
    } else
#endif
    {
        av_assert0(argc == 5);
        public_sdp(argv[1], argv[2], argv[3], atoi(argv[4]));
    }
    av_packet_free(&packet);
    fprintf(stderr, "calls=%d closes=%d errors=%d warnings=%d faults=%d,%d,%d,%d,%d "
                    "adu_bytes=%"PRId64" frames=%d pcm_bytes=%"PRId64"\n",
            calls, closes, errors, warnings, failures[1], failures[2], failures[3],
            failures[4], failures[5], public_bytes, frames, pcm_bytes);
    return ferror(stdout) != 0;
}
