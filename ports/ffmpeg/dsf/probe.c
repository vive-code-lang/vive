/* Exercise the registered DSF callbacks, including partial AVIO reads and generic timestamp seeking. */
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavutil/mem.h"

typedef struct {
    FILE *file;
    int quantum;
    int64_t fail_at;
} Reader;

static int read_some(void *opaque, uint8_t *dst, int size)
{
    Reader *r = opaque;
    int64_t pos = ftell(r->file);
    if (r->fail_at >= 0 && pos >= r->fail_at)
        return AVERROR(EIO);
    if (r->fail_at >= 0)
        size = FFMIN(size, r->fail_at - pos);
    size_t n = fread(dst, 1, FFMIN(r->quantum, size), r->file);
    return n ? (int)n : AVERROR_EOF;
}

static int64_t seek_file(void *opaque, int64_t pos, int whence)
{
    Reader *r = opaque;
    if (whence == AVSEEK_SIZE) {
        long original = ftell(r->file);
        assert(!fseek(r->file, 0, SEEK_END));
        long length = ftell(r->file);
        assert(!fseek(r->file, original, SEEK_SET));
        return length;
    }
    return fseek(r->file, pos, whence & ~AVSEEK_FORCE) ? AVERROR(EIO) : ftell(r->file);
}

static int scores(const FFInputFormat *format)
{
    uint8_t signature[16 + AVPROBE_PADDING_SIZE] = { 'D', 'S', 'D', ' ', 28 };
    int checked = 0;
    AVProbeData p = { .filename = "test.bin", .buf = signature };
    for (int length = 0; length <= 16; length++) {
        p.buf_size = length;
        assert(format->read_probe(&p) == (length >= 12 ? AVPROBE_SCORE_MAX : 0));
        checked++;
        for (int i = 0; i < 12; i++) {
            for (int b = 0; b < 8; b++) {
                signature[i] ^= 1 << b;
                assert(!format->read_probe(&p));
                checked++;
                signature[i] ^= 1 << b;
            }
        }
    }
    printf("probe cases %d\n", checked);
    return 0;
}

static int report(AVFormatContext *s, AVPacket *pkt, int direct)
{
    int rc = direct ? ffifmt(s->iformat)->read_packet(s, pkt) : av_read_frame(s, pkt);
    printf("packet %d %d %d %"PRId64" %"PRId64" %"PRId64" %d\n",
           rc, pkt->stream_index, pkt->size, pkt->pos, pkt->pts, pkt->duration, !!pkt->buf);
    if (rc >= 0) {
        assert(fwrite(pkt->data, 1, pkt->size, stdout) == (size_t)pkt->size);
        putchar('\n');
    }
    av_packet_unref(pkt);
    return rc;
}

int main(int argc, char **argv)
{
    const AVInputFormat *input = av_find_input_format("dsf");
    if (!input) return 1;
    if (argc == 2 && !strcmp(argv[1], "--scores"))
        return scores(ffifmt(input));
    if (argc != 6) return 1;
    Reader r = { fopen(argv[2], "rb"), atoi(argv[3]), atoll(argv[4]) };
    assert(r.file && r.quantum > 0);
    AVIOContext *io = avio_alloc_context(av_malloc(37), 37, 0, &r, read_some, NULL,
                                          !strcmp(argv[1], "file") ? seek_file : NULL);
    AVFormatContext *s = avformat_alloc_context();
    AVPacket *p = av_packet_alloc();
    assert(io && s && p);
    av_log_set_level(AV_LOG_QUIET);
    s->pb = io;
    s->flags |= AVFMT_FLAG_CUSTOM_IO;
    if (strcmp(argv[5], "seek"))
        s->flags |= AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
    int rc = avformat_open_input(&s, NULL, input, NULL);
    printf("open %d\n", rc);
    if (rc >= 0) {
        AVStream *st = s->streams[0];
        AVCodecParameters *par = st->codecpar;
        char desc[80];
        av_channel_layout_describe(&par->ch_layout, desc, sizeof(desc));
        printf("streams %d chapters %d codec %d channels %s rate %d bps %"PRId64" block %d tb %d/%d\n",
               s->nb_streams, s->nb_chapters, par->codec_id, desc, par->sample_rate,
               par->bit_rate, par->block_align, st->time_base.num, st->time_base.den);
        int denied = !strcmp(argv[5], "seek") ? -1 : atoi(argv[5]);
        int count = 0;
        while (1) {
            if (count == denied) av_max_alloc(1);
            rc = report(s, p, denied >= 0);
            if (count == denied) av_max_alloc(INT_MAX);
            if (rc < 0) break;
            count++;
        }
        if (!strcmp(argv[5], "seek")) {
            const int64_t stamps[] = { 0, 32, 63, 64, 223, 16, 8192, -32 };
            for (size_t i = 0; i < sizeof(stamps)/sizeof(*stamps); i++) {
                int res = av_seek_frame(s, 0, stamps[i], AVSEEK_FLAG_BACKWARD);
                printf("seek %"PRId64" %d\n", stamps[i], res);
                if (res >= 0) report(s, p, 0);
            }
        }
    }
    avformat_close_input(&s);
    av_packet_free(&p);
    av_freep(&io->buffer);
    avio_context_free(&io);
    fclose(r.file);
}
