/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/intreadwrite.h"

typedef struct {
    const uint8_t *data;
    int64_t size, pos;
    int seekable, chunk, deny;
} Input;

static const char *fault;
static int phase;
static int is(const char *name) { return !strcmp(name, fault); }

static int read_input(void *raw, uint8_t *dst, int size)
{
    Input *in = raw;
    int count = FFMIN(size, FFMIN(in->chunk, in->size - in->pos));
    if (count <= 0)
        return is("io-eof") ? AVERROR(EIO) : AVERROR_EOF;
    memcpy(dst, in->data + in->pos, count);
    in->pos += count;
    return count;
}

static int64_t seek_input(void *raw, int64_t offset, int whence)
{
    Input *in = raw;
    whence &= ~AVSEEK_FORCE;
    if (whence == AVSEEK_SIZE) return in->size;
    if (!in->seekable || in->deny) return AVERROR(ESPIPE);
    int64_t pos = offset + (whence == SEEK_SET ? 0 : whence == SEEK_END ? in->size : in->pos);
    if (pos < 0 || pos > in->size) return AVERROR(EIO);
    return in->pos = pos;
}

static void emit(const uint8_t *data, unsigned size)
{
    uint8_t length[4];
    AV_WB32(length, size);
    fwrite(length, 1, 4, stdout);
    fwrite(data, 1, size, stdout);
}

static int observe(int argc, char **argv)
{
    if (argc != 6) return 2;
    int direct = !strcmp(argv[1], "direct"), limit = atoi(argv[2]), chunk = atoi(argv[3]);
    int seekable = atoi(argv[4]);
    fault = argv[5];
    av_log_set_level(AV_LOG_QUIET);
    uint8_t length[4];
    if (fread(length, 1, 4, stdin) != 4) return 2;
    unsigned size = AV_RB32(length);
    uint8_t *input = av_mallocz((size_t)size + AVPROBE_PADDING_SIZE);
    if (!input || fread(input, 1, size, stdin) != size) return 2;
    const AVInputFormat *format = av_find_input_format("ape");
    if (!strcmp(argv[1], "probe")) {
        AVProbeData probe = { .filename = "input.bin", .buf = input, .buf_size = size };
        printf("%d\n", ffifmt(format)->read_probe(&probe));
        av_free(input);
        return 0;
    }
    Input memory = { input, size, 0, seekable, chunk };
    AVIOContext *io = avio_alloc_context(av_malloc(73), 73, 0, &memory, read_input, NULL,
                                         seekable ? seek_input : NULL);
    AVFormatContext *fmt = avformat_alloc_context();
    AVPacket *packet = av_packet_alloc(), *held = av_packet_alloc();
    if (!io || !fmt || !packet || !held) return 2;
    fmt->pb = io;
    fmt->flags |= AVFMT_FLAG_CUSTOM_IO;
    int rc = avformat_open_input(&fmt, NULL, format, NULL);
    fprintf(stderr, "OPEN %d %d\n", rc, fmt ? fmt->nb_streams : 0);
    if (rc >= 0) {
        AVStream *stream = fmt->streams[0];
        AVCodecParameters *codec = stream->codecpar;
        fprintf(stderr, "STREAM %d %d %d %d %"PRId64" %"PRId64" %d %d\n",codec->codec_id,
                codec->sample_rate, codec->ch_layout.nb_channels, codec->bits_per_coded_sample,
                stream->nb_frames, stream->duration, codec->extradata_size, avformat_index_get_entries_count(stream));
        emit(codec->extradata, codec->extradata_size);
        for (phase = 0; phase < limit; phase++) {
            if (phase == 1 && (!strncmp(fault,"seek-",5) || is("no-index"))) {
                int count = avformat_index_get_entries_count(stream);
                const AVIndexEntry *entry = count ? avformat_index_get_entry(stream, count - 1) : NULL;
                int64_t ts = is("seek-first") ? 0 : entry ? entry->timestamp : 0;
                int flags = is("no-index") ? 0 : AVSEEK_FLAG_BACKWARD;
                if (is("no-index")) ts = INT64_MAX;
                memory.deny = is("seek-refused");
                rc = direct ? ffifmt(format)->read_seek(fmt,0,ts,flags) : av_seek_frame(fmt,0,ts,flags);
                memory.deny = 0;
                fprintf(stderr, "SEEK %"PRId64" %d\n",ts,rc);
            }
            if (!phase && is("alloc-before")) av_max_alloc(1);
            rc = direct ? ffifmt(format)->read_packet(fmt,packet) : av_read_frame(fmt,packet);
            if (!phase && is("alloc-before")) av_max_alloc(SIZE_MAX);
            fprintf(stderr,"READ %d %d %d %d %"PRId64" %"PRId64" %"PRId64" %d\n",
                    phase,rc,packet->size,packet->stream_index,packet->pts,packet->dts,
                    packet->duration,!!packet->buf);
            if (rc >= 0 && packet->size && packet->stream_index == 0) {
                emit(packet->data, packet->size);
                if (!held->buf && av_packet_ref(held, packet) < 0) return 2;
            }
            av_packet_unref(packet);
            if (rc < 0 && !(is("step-after-error") && rc == AVERROR_INVALIDDATA) &&
                (phase || !(is("alloc-before")))) break;
        }
    }
    avformat_close_input(&fmt);
    av_packet_free(&packet);
    fprintf(stderr, "CLOSE %d\n",!!held->buf);
    if (held->buf) emit(held->data, held->size);
    av_packet_free(&held);
    av_freep(&io->buffer); avio_context_free(&io); av_free(input);
    return 0;
}

int main(int argc, char **argv)
{
    int ch;
    while ((ch = fgetc(stdin)) != EOF) {
        ungetc(ch, stdin);
        if (observe(argc, argv)) return 2;
    }
    return 0;
}
