/* Public AVFormatContext client. Its AVIO reader produces the same physical short reads on files and pipes. */
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/rawdec.h"
#include "libavcodec/avcodec.h"
#include "libavutil/avstring.h"
#include "libavutil/mem.h"

typedef struct Source {
    FILE *file;
    int maximum;
    int64_t position, error_at;
} Source;

static int read_some(void *opaque, uint8_t *data, int size)
{
    Source *s = opaque;
    if (s->error_at >= 0) {
        if (s->position >= s->error_at)
            return AVERROR(EIO);
        size = FFMIN(size, s->error_at - s->position);
    }
    size = FFMIN(size, s->maximum);
    size_t n = fread(data, 1, size, s->file);
    s->position += n;
    return n ? (int)n : ferror(s->file) ? AVERROR(EIO) : AVERROR_EOF;
}

static int64_t seek(void *opaque, int64_t pos, int whence)
{
    Source *s = opaque;
    if (whence == AVSEEK_SIZE) {
        if (fseek(s->file, 0, SEEK_END))
            return AVERROR(EIO);
        long size = ftell(s->file);
        assert(!fseek(s->file, s->position, SEEK_SET));
        return size;
    }
    if (fseek(s->file, pos, whence))
        return AVERROR(EIO);
    return s->position = ftell(s->file);
}

static void metadata(const char *stage, AVFormatContext *s)
{
    assert(s->nb_streams == 1);
    AVStream *st = s->streams[0];
    AVCodecParameters *p = st->codecpar;
    printf("%s %s %s %s %"PRId64" %d/%d %d %d/%d %d/%d %d %d %d %d %d\n",
           stage, s->iformat->name, av_get_media_type_string(p->codec_type), avcodec_get_name(p->codec_id),
           st->start_time, st->time_base.num, st->time_base.den, st->pts_wrap_bits,
           st->avg_frame_rate.num, st->avg_frame_rate.den, st->r_frame_rate.num, st->r_frame_rate.den,
           p->sample_rate, p->ch_layout.nb_channels, p->width, p->height, p->extradata_size);
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--roster")) {
        const AVInputFormat *input;
        void *cursor = NULL;
        while ((input = av_demuxer_iterate(&cursor))) {
            const FFInputFormat *f = ffifmt(input);
            const char *header = f->read_header == ff_raw_video_read_header ? "video" :
                                 f->read_header == ff_raw_audio_read_header ? "audio" :
                                 f->read_header == ff_raw_subtitle_read_header ? "subtitle" : "native";
            printf("%s %s %s\n", input->name, header, f->read_packet == ff_raw_read_partial_packet ? "partial" : "native");
        }
        return 0;
    }
    assert(argc == 10);
    const char *format = argv[1], *path = argv[2];
    int pipe_input = !strcmp(path, "pipe:0");
    Source source = { .file = pipe_input ? stdin : fopen(path, "rb"), .maximum = atoi(argv[6]),
                      .error_at = strtoll(argv[7], NULL, 10) };
    int chunks = !strcmp(argv[5], "chunks");
    AVIOContext *pb = avio_alloc_context(av_malloc(4096), 4096, 0, &source, read_some, NULL, pipe_input ? NULL : seek);
    AVFormatContext *s = avformat_alloc_context();
    AVPacket *pkt = av_packet_alloc();
    AVDictionary *options = NULL;
    const AVInputFormat *demux = strcmp(format, "auto") ? av_find_input_format(format) : NULL;
    FILE *payload = fopen(argv[8], "wb");
    assert(source.file && source.maximum > 0 && pb && s && pkt && payload && (demux || !strcmp(format,"auto")));
    s->pb = pb;
    if (chunks)
        s->flags |= AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
    if (strcmp(argv[3], "-")) assert(!av_dict_set(&options, "raw_packet_size", argv[3], 0));
    if (strcmp(argv[4], "-")) assert(!av_dict_set(&options, "framerate", argv[4], 0));
    int ret = avformat_open_input(&s, NULL, demux, &options);
    printf("open %d\n", ret);
    av_dict_free(&options);
    if (ret == 0) {
        metadata("before", s);
        if (!chunks) {
            ret = avformat_find_stream_info(s, NULL);
            printf("info %d\n", ret);
            metadata("after", s);
        }
        if (strcmp(argv[9], "header")) {
            while ((ret = av_read_frame(s, pkt)) >= 0) {
                printf("packet %d %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64"\n",
                       pkt->stream_index, pkt->size, pkt->flags, pkt->pos, pkt->pts, pkt->dts, pkt->duration);
                assert(fwrite(pkt->data, 1, pkt->size, payload) == (size_t)pkt->size);
                av_packet_unref(pkt);
            }
            printf("stop %d %d\n", ret, pkt->size);
            ret = av_read_frame(s, pkt);
            printf("drain %d %d\n", ret, pkt->size);
        }
        avformat_close_input(&s);
    }
    av_packet_free(&pkt);
    fclose(payload);
    av_freep(&pb->buffer);
    avio_context_free(&pb);
    if (!pipe_input)
        fclose(source.file);
}
