/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavformat/avformat.h"
#include "libavutil/mem.h"
#include "libavutil/time.h"
#include <time.h>

static int released, fail_peak_alloc, fail_extrema, extrema_channels;
static void *test_calloc(size_t count, size_t width)
{
    if (fail_extrema && count == extrema_channels && width == sizeof(int16_t) && !--fail_extrema) {
        printf("extrema %zu %zu\n", count, width);
        return NULL;
    }
    return av_calloc(count, width);
}
static void *test_realloc(void *ptr, unsigned *capacity, size_t size)
{
    if (fail_peak_alloc) {
        fail_peak_alloc = 0;
        printf("growth %zu\n", size);
        return NULL;
    }
    return av_fast_realloc(ptr, capacity, size);
}
static int fail_stamp;
static int64_t micros = 1003456000;

static int64_t test_clock(void) { return micros; }
static size_t test_stamp(char *dst, size_t size, const char *fmt, const struct tm *time)
{
    return fail_stamp ? 0 : strftime(dst, size, fmt, time);
}

#define av_calloc test_calloc
#define av_fast_realloc test_realloc
#define av_gettime test_clock
#define strftime test_stamp
#include PEAK_UNIT
#undef strftime
#undef av_gettime
#undef av_fast_realloc
#undef av_calloc

static void drop_ref(void *opaque, uint8_t *data) { released++; }

/* A thirteen-byte AVIO buffer exposes the original header write and seek boundaries. */
typedef struct {
    FILE *file;
    int writes, seeks, fail_write, fail_seek;
    int64_t end, mark;
    AVFormatContext *format;
    int reenter;
} Sink;

static int write_sink(void *opaque, const uint8_t *data, int size)
{
    Sink *sink = opaque;
    int64_t pos = ftello(sink->file);
    printf("write %lld %d\n", (long long)pos, size);
    if (++sink->writes == sink->fail_write || fwrite(data,1,size,sink->file) != size)
        return AVERROR(EIO);
    if (pos + size > sink->end) sink->end = pos + size;
    if (sink->reenter && sink->mark >= 0 && pos + size >= sink->mark + 12) {
        sink->reenter = 0;
        av_opt_set_int(sink->format->priv_data, "peak_block_size", 23, 0);
        puts("updated block size while writing levl");
    }
    return size;
}

static int64_t seek_sink(void *opaque, int64_t offset, int whence)
{
    Sink *sink = opaque;
    if (whence == AVSEEK_SIZE) return sink->end;
    printf("seek %lld %d\n", (long long)offset, whence);
    if (++sink->seeks == sink->fail_seek || fseeko(sink->file,offset,whence))
        return AVERROR(EIO);
    return ftello(sink->file);
}

static int init_range(void)
{
    const int counts[] = { INT_MAX / 4, INT_MAX / 4 + 1, 2 };
    AVCodecParameters par = { .codec_id = AV_CODEC_ID_PCM_S16LE };
    AVStream stream = { .codecpar = &par };
    AVStream *streams[] = { &stream };
    WAVMuxContext w = { .peak_ppv = 2, .peak_format = 2 };
    AVFormatContext s = { .priv_data = &w, .streams = streams, .nb_streams = 1 };
    av_log_set_level(AV_LOG_QUIET);
    av_max_alloc(64);
    for (size_t i = 0; i < FF_ARRAY_ELEMS(counts); i++) {
        par.ch_layout.nb_channels = counts[i];
        w.size_increment = 17;
        int status = peak_init_writer(&s);
        printf("%d %d %u %d %d\n", counts[i], status, w.size_increment,
               !!w.peak_maxpos, !!w.peak_maxneg);
        wav_deinit(&s);
    }
    av_max_alloc(INT_MAX);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--init-range"))
        return init_range();
    if (argc < 10) return 2;
    setvbuf(stdout, NULL, _IONBF, 0);
    AVFormatContext *s = NULL;
    if (avformat_alloc_output_context2(&s, NULL, "wav", argv[1]) < 0) return 2;
    AVStream *st = avformat_new_stream(s, NULL);
    AVPacket *pkt = av_packet_alloc();
    const char *io = getenv("VIVE_WAV_PEAK_AVIO");
    Sink sink = { .mark = -1, .format = s };
    if (!st || !pkt) return 2;
    if (io) {
        sink.reenter = !strcmp(io, "reenter");
        sink.file = fopen(argv[1], "w+b");
        sink.fail_write = !strcmp(io,"write-fault") ? 5 : 0;
        sink.fail_seek = !strcmp(io,"seek-fault") ? 2 : 0;
        if (!sink.file || !(s->pb = avio_alloc_context(av_malloc(sink.reenter ? 1 : 13),sink.reenter ? 1 : 13,1,&sink,NULL,write_sink,
                                                        strcmp(io,"pipe") ? seek_sink : NULL))) return 2;
        s->flags |= AVFMT_FLAG_CUSTOM_IO;
    } else if (avio_open(&s->pb, argv[1], AVIO_FLAG_WRITE) < 0) return 2;
    av_log_set_level(AV_LOG_ERROR);
    s->flags |= AVFMT_FLAG_BITEXACT;
    int width = strncmp(argv[2], "s16", 3) && strncmp(argv[2], "u16", 3) ? 1 : 2;
    int channels = atoi(argv[3]);
    enum AVCodecID id = !strcmp(argv[2], "u8") ? AV_CODEC_ID_PCM_U8 :
                        !strcmp(argv[2], "s8") ? AV_CODEC_ID_PCM_S8 :
                        !strcmp(argv[2], "u16") ? AV_CODEC_ID_PCM_U16LE :
                        !strcmp(argv[2], "alaw") ? AV_CODEC_ID_PCM_ALAW : AV_CODEC_ID_PCM_S16LE;
    st->codecpar->codec_id = id;
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->sample_rate = 8000;
    st->codecpar->block_align = channels * width;
    st->codecpar->bits_per_coded_sample = width * 8;
    av_channel_layout_default(&st->codecpar->ch_layout, channels);
    st->time_base = (AVRational){1, 8000};
    AVDictionary *opts = NULL;
    av_dict_set(&opts, "write_peak", argv[7], 0);
    av_dict_set(&opts, "peak_format", argv[4], 0);
    av_dict_set(&opts, "peak_ppv", argv[5], 0);
    av_dict_set(&opts, "peak_block_size", argv[6], 0);
    fail_extrema = !strcmp(argv[8],"calloc-pos") ? 1 : !strcmp(argv[8],"calloc-neg") ? 2 : 0;
    extrema_channels = channels;
    if (!strncmp(argv[8], "stamp-", 6)) {
        s->flags &= ~AVFMT_FLAG_BITEXACT;
        if (!strcmp(argv[8], "stamp-negative")) micros = -1001000;
        fail_stamp = !strcmp(argv[8], "stamp-error");
    }
    int ret = avformat_write_header(s, &opts);
    fail_extrema = 0;
    av_dict_free(&opts);
    printf("header %d\n", ret);
    if (ret >= 0) {
        for (int k = 9; k < argc; k++) {
            const char *mode = argv[8], *hex = argv[k];
            int length = strlen(hex) / 2, page = sysconf(_SC_PAGESIZE);
            int extra = !strcmp(mode, "padded") || !strcmp(mode,"interior") ||
                        !strcmp(mode, "short") || !strcmp(mode, "before") || !strcmp(mode, "unref-padded");
            uint8_t *map = mmap(NULL, page * 2, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
            if (map == MAP_FAILED || length >= page-2 || mprotect(map+page,page,PROT_NONE)) return 2;
            pkt->data = map + page - length - extra;
            for (int i = 0; i < length; i++) {
                unsigned u;
                if (sscanf(hex + 2*i, "%2x", &u) != 1) return 2;
                pkt->data[i] = u;
            }
            if (extra) pkt->data[length] = 0x7f;
            int unref = !strncmp(mode,"unref-",6);
            int prefix = !strcmp(mode, "interior") ? 1 : !strcmp(mode,"before") ? -1 : 0;
            if (!unref) {
                int cap = length + extra + prefix - (!strcmp(mode,"short") ? extra+1 : 0);
                pkt->buf = av_buffer_create(pkt->data-prefix,cap,drop_ref,NULL,AV_BUFFER_FLAG_READONLY);
                if (!pkt->buf) return 2;
            }
            pkt->size = length;
            pkt->stream_index = st->index;
            pkt->pts = pkt->dts = k-9;
            pkt->duration = 1;
            uint8_t *data = pkt->data;
            AVBufferRef *owned = pkt->buf;
            if (!strcmp(mode,"growth-fail")) fail_peak_alloc = 1;
            if (!strcmp(mode, "growth-range")) {
                WAVMuxContext *w = s->priv_data;
                w->peak_outbuf_bytes = 1;
                w->size_increment = INT_MAX;
            }
            ret = av_write_frame(s,pkt);
            printf("packet %d %d %d %d\n",ret,pkt->data==data,pkt->buf==owned,released);
            av_packet_unref(pkt);
            printf("release %d\n",released);
            munmap(map,page*2);
            if (ret < 0 && strcmp(mode,"growth-fail")) break;
        }
        if (!strcmp(argv[8], "partial-oom")) fail_peak_alloc = 1;
        if (sink.reenter) {
            avio_flush(s->pb);
            sink.mark = avio_tell(s->pb);
        }
        ret = av_write_trailer(s);
        printf("trailer %d\n",ret);
    }
    av_packet_free(&pkt);
    if (io) {
        avio_flush(s->pb);
        printf("final %lld %d\n", (long long)sink.end, s->pb->error);
        av_freep(&s->pb->buffer);
        avio_context_free(&s->pb);
        fclose(sink.file);
    } else avio_closep(&s->pb);
    avformat_free_context(s);
    return 0;
}
