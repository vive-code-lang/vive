/* Exercise FFmpeg's actual packet parser and named decoder. Write decoded PCM. */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <libavutil/mem.h>
#include <libavutil/cpu.h>
#include <libavutil/samplefmt.h>

typedef struct {
    AVCodecContext *ctx;
    AVFrame *frame;
    FILE *out;
    int frames;
    int64_t samples;
} Decode;

static int drain(Decode *d)
{
    int ret;
    while ((ret = avcodec_receive_frame(d->ctx, d->frame)) >= 0) {
        AVFrame *f = d->frame;
        int channels = f->ch_layout.nb_channels;
        int bytes = av_get_bytes_per_sample(f->format);
        int planar = av_sample_fmt_is_planar(f->format);
        size_t length = (size_t)f->nb_samples * channels * bytes;
        if (d->out) {
            if (planar && channels > 1) {
                uint8_t *packed = av_malloc(length);
                if (!packed) return AVERROR(ENOMEM);
                for (int i = 0; i < f->nb_samples; ++i)
                    for (int ch = 0; ch < channels; ++ch)
                        memcpy(packed + (i * channels + ch) * bytes, f->extended_data[ch] + i * bytes, bytes);
                if (fwrite(packed, 1, length, d->out) != length) return AVERROR(EIO);
                av_free(packed);
            } else if (fwrite(f->data[0], 1, length, d->out) != length) return AVERROR(EIO);
        }
        d->frames++;
        d->samples += f->nb_samples;
        av_frame_unref(d->frame);
    }
    return ret == AVERROR(EAGAIN) || ret == AVERROR_EOF ? 0 : ret;
}

static int packet(Decode *d, AVPacket *packet, uint8_t *data, int n)
{
    packet->data = data;
    packet->size = n;
    int ret = avcodec_send_packet(d->ctx, packet);
    return ret < 0 ? ret : drain(d);
}

static int demux(const AVCodec *codec, const char *source, const char *target)
{
    AVFormatContext *fmt = NULL;
    AVPacket *pkt = av_packet_alloc();
    Decode d = { .ctx = avcodec_alloc_context3(codec), .frame = av_frame_alloc() };
    if (strcmp(target, "-")) d.out = fopen(target, "wb");
    if (!pkt || !d.ctx || !d.frame || avformat_open_input(&fmt, source, NULL, NULL) < 0 ||
        avformat_find_stream_info(fmt, NULL) < 0) return 2;
    int stream = av_find_best_stream(fmt, AVMEDIA_TYPE_AUDIO, -1, -1, NULL, 0);
    if (stream < 0 || avcodec_parameters_to_context(d.ctx, fmt->streams[stream]->codecpar) < 0) return 2;
    d.ctx->thread_count = 1;
    int ret = avcodec_open2(d.ctx, codec, NULL);
    while (ret >= 0 && av_read_frame(fmt, pkt) >= 0) {
        if (pkt->stream_index == stream) {
            ret = avcodec_send_packet(d.ctx, pkt);
            if (ret >= 0) ret = drain(&d);
        }
        av_packet_unref(pkt);
    }
    if (ret >= 0) ret = avcodec_send_packet(d.ctx, NULL);
    if (ret >= 0) ret = drain(&d);
    fprintf(stderr, "%s frames=%d samples=%"PRId64" format=%s status=%d\n", codec->name,
            d.frames, d.samples, av_get_sample_fmt_name(d.ctx->sample_fmt), ret);
    if (d.out) fclose(d.out);
    av_packet_free(&pkt);
    av_frame_free(&d.frame);
    avcodec_free_context(&d.ctx);
    avformat_close_input(&fmt);
    return ret < 0 || d.frames == 0;
}

static const char *round_name(void) {
    switch (fegetround()) {
        case FE_TONEAREST: return "nearest";
        case FE_UPWARD: return "up";
        case FE_DOWNWARD: return "down";
        case FE_TOWARDZERO: return "zero";
    }
    return "unknown";
}
static void report_round(void) { fprintf(stderr,"mpa-round-exit=%s\n",round_name()); }

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    if (getenv("MPA_FLAGS") && !strcmp(getenv("MPA_FLAGS"), "scalar")) av_force_cpu_flags(0);
    const char *rounding = getenv("MPA_ROUND");
    if (rounding) {
        int mode = !strcmp(rounding, "down") ? FE_DOWNWARD : !strcmp(rounding, "up") ? FE_UPWARD :
                   !strcmp(rounding, "zero") ? FE_TOWARDZERO : FE_TONEAREST;
        if (fesetround(mode)) return 2;
        fprintf(stderr,"mpa-round-entry=%s\n",round_name());
        atexit(report_round);
    }
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    if (codec && !strcmp(argv[3], "demux")) return demux(codec, argv[2], argv[4]);
    FILE *in = fopen(argv[2], "rb");
    if (!in || !codec) return 2;
    fseek(in, 0, SEEK_END);
    int64_t total = ftell(in);
    rewind(in);
    int chunk = atoi(argv[3]);
    if (!chunk) chunk = total;
    uint8_t *buffer = av_mallocz(chunk + AV_INPUT_BUFFER_PADDING_SIZE);
    AVCodecParserContext *parser = av_parser_init(codec->id);
    Decode d = { .ctx = avcodec_alloc_context3(codec), .frame = av_frame_alloc() };
    if (strcmp(argv[4], "-") != 0) d.out = fopen(argv[4], "wb");
    AVPacket *pkt = av_packet_alloc();
    if (!buffer || !parser || !d.ctx || !d.frame || !pkt) return 2;
    d.ctx->thread_count = 1;
    if (avcodec_open2(d.ctx, codec, NULL) < 0) return 2;
    int64_t pos = 0;
    int n, ret = 0;
    while ((n = fread(buffer, 1, chunk, in)) > 0) {
        int at = 0;
        memset(buffer + n, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        while (at < n) {
            int size = 0;
            uint8_t *data = NULL;
            int used = av_parser_parse2(parser, d.ctx, &data, &size, buffer + at, n - at,
                                        AV_NOPTS_VALUE, AV_NOPTS_VALUE, pos + at);
            if (used < 0 || (!used && !size)) return 3;
            if (size && (ret = packet(&d, pkt, data, size)) < 0) goto done;
            at += used;
        }
        pos += n;
    }
    uint8_t *last = NULL;
    int last_size = 0;
    av_parser_parse2(parser, d.ctx, &last, &last_size, NULL, 0, AV_NOPTS_VALUE, AV_NOPTS_VALUE, pos);
    if (last_size && (ret = packet(&d, pkt, last, last_size)) < 0) goto done;
    ret = avcodec_send_packet(d.ctx, NULL);
    if (ret >= 0) ret = drain(&d);
done:
    fprintf(stderr, "%s frames=%d samples=%"PRId64" format=%s status=%d\n", codec->name,
            d.frames, d.samples, av_get_sample_fmt_name(d.ctx->sample_fmt), ret);
    if (d.out) fclose(d.out);
    av_packet_free(&pkt);
    av_frame_free(&d.frame);
    av_parser_close(parser);
    avcodec_free_context(&d.ctx);
    av_free(buffer);
    fclose(in);
    return ret < 0 || d.frames == 0;
}
