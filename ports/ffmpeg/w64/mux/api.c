/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#define _FILE_OFFSET_BITS 64
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/mux.h"
#include "libavformat/riff.h"
#include "libavutil/mem.h"

typedef struct {
    FILE *file;
    int64_t length, bytes_until_error;
    int seeks, fail_seek;
    AVFormatContext *switch_format;
    AVIOContext *next;
} Output;

int ff_put_wav_header(AVFormatContext *, AVIOContext *, AVCodecParameters *, int);
int w64_test_ff_put_wav_header(AVFormatContext *s, AVIOContext *pb, AVCodecParameters *par, int flags)
{
    if (getenv("W64_DESCRIPTOR_FAILURE")) return AVERROR(EINVAL);
    return ff_put_wav_header(s, pb, par, flags);
}

static AVFormatContext *descriptor_context;
static AVCodecParameters *detached;

static void observe_descriptor(void *opaque, int level, const char *message, va_list args)
{
    if (opaque != descriptor_context || level > AV_LOG_ERROR)
        return;
    vfprintf(stderr, message, args);
    if (!detached && strstr(message, "constant frame size")) {
        AVStream *st = descriptor_context->streams[0];
        AVCodecParameters *next = avcodec_parameters_alloc();
        if (!next || avcodec_parameters_copy(next, st->codecpar) < 0)
            exit(3);
        detached = st->codecpar;
        next->codec_id = AV_CODEC_ID_PCM_ALAW;
        st->codecpar = next;
    }
}

static int write_data(void *opaque, const uint8_t *buf, int length)
{
    Output *out = opaque;
    if (out->switch_format) {
        out->switch_format->pb = out->next;
        out->switch_format = NULL;
    }
    if (out->bytes_until_error >= 0 && length > out->bytes_until_error) {
        puts("write-fault");
        return AVERROR(EIO);
    }
    if (out->bytes_until_error >= 0) out->bytes_until_error -= length;
    if (fwrite(buf, 1, length, out->file) != length) return AVERROR(EIO);
    out->length = FFMAX(out->length, ftello(out->file));
    return length;
}

static int64_t seek_output(void *opaque, int64_t pos, int mode)
{
    Output *out = opaque;
    if (mode == AVSEEK_SIZE) return out->length;
    if (++out->seeks == out->fail_seek) {
        puts("seek-fault");
        return AVERROR(EIO);
    }
    if (fseeko(out->file, pos, mode)) return AVERROR(EIO);
    return ftello(out->file);
}

int main(int argc, char **argv)
{
    if (argc != 9) return 2;
    Output output = { .file = fopen(argv[1], "w+b"), .bytes_until_error = atoll(argv[6]), .fail_seek = atoi(argv[7]) };
    if (!output.file) return 1;
    int cap = atoi(argv[4]), can_seek = atoi(argv[5]);
    AVFormatContext *s = NULL;
    AVPacket *pkt = av_packet_alloc();
    if (avformat_alloc_output_context2(&s, NULL, argv[2], NULL) < 0) return 1;
    AVIOContext *pb = avio_alloc_context(av_malloc(cap), cap, 1, &output, NULL, write_data, can_seek ? seek_output : NULL);
    AVStream *st = avformat_new_stream(s, NULL);
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = !strcmp(argv[3], "alaw") ? AV_CODEC_ID_PCM_ALAW : AV_CODEC_ID_PCM_S16LE;
    st->codecpar->sample_rate = 8000;
    st->codecpar->block_align = st->codecpar->codec_id == AV_CODEC_ID_PCM_ALAW ? 1 : 2;
    st->codecpar->bits_per_coded_sample = st->codecpar->block_align * 8;
    av_channel_layout_default(&st->codecpar->ch_layout, 1);
    st->time_base = (AVRational){1, 8000};
    s->pb = pb;
    s->flags |= AVFMT_FLAG_CUSTOM_IO | AVFMT_FLAG_BITEXACT;
    av_log_set_level(AV_LOG_QUIET);
    int rebind = !strcmp(argv[8], "rebind");
    Output alternate = { .bytes_until_error = -1 };
    AVIOContext *next = NULL;
    if (rebind) {
        alternate.file = tmpfile();
        if (!alternate.file) return 1;
        next = avio_alloc_context(av_malloc(1), 1, 1, &alternate, NULL, write_data, NULL);
        output.switch_format = s;
        output.next = next;
    }
    if (!strcmp(argv[8], "descriptor-rebind")) {
        st->codecpar->codec_id = AV_CODEC_ID_ADPCM_SWF;
        st->codecpar->codec_tag = ('S' << 8) + 'F';
        st->codecpar->block_align = 0;
        descriptor_context = s;
        av_log_set_level(AV_LOG_ERROR);
        av_log_set_callback(observe_descriptor);
    }
    int ret = avformat_write_header(s, NULL);
    if (descriptor_context)
        av_log_set_callback(av_log_default_callback);
    printf("header %d io %"PRId64" error %d\n", ret, avio_tell(pb), pb->error);
    if (rebind) {
        avio_flush(next);
        printf("alternate %"PRId64" current %d\n", alternate.length, s->pb == next);
        s->pb = pb;
    }
    if (ret >= 0 && !rebind) {
        int direct = !strcmp(argv[8], "direct");
        if (!strcmp(argv[8], "sparse")) {
            int64_t start = avio_tell(pb);
            if (avio_seek(pb, start + (INT64_C(1) << 32), SEEK_SET) < 0) return 1;
        }
        const int64_t timeline[] = { 11, -3, AV_NOPTS_VALUE, 20 };
        if (strcmp(argv[8], "empty")) {
            for (int i = 0; i < 4; i++) {
                int n = (5 + i) * st->codecpar->block_align;
                if (av_new_packet(pkt, n) < 0) return 1;
                for (int k = 0; k < n; k++) pkt->data[k] = 71 + i * 19 + k;
                pkt->pts = pkt->dts = direct ? timeline[i] : i * 10;
                pkt->duration = 5 + i;
                pkt->stream_index = st->index;
                ret = direct ? ffofmt(s->oformat)->write_packet(s, pkt) : av_write_frame(s, pkt);
                printf("packet %d io %"PRId64" error %d\n", ret, avio_tell(pb), pb->error);
                av_packet_unref(pkt);
                if (ret < 0) break;
            }
        }
        ret = av_write_trailer(s);
        printf("trailer %d io %"PRId64" error %d\n", ret, avio_tell(pb), pb->error);
    }
    avio_flush(pb);
    printf("output %"PRId64" seeks %d error %d\n", output.length, output.seeks, pb->error);
    av_packet_free(&pkt);
    avformat_free_context(s);
    avcodec_parameters_free(&detached);
    av_freep(&pb->buffer);
    avio_context_free(&pb);
    if (next) {
        av_freep(&next->buffer);
        avio_context_free(&next);
        fclose(alternate.file);
    }
    fclose(output.file);
    return 0;
}
