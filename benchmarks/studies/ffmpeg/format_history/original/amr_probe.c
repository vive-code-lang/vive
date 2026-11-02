#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"

typedef struct {
    const uint8_t *data;
    int left;
} Input;

static int read_bytes(void *opaque, uint8_t *buf, int size)
{
    Input *input = opaque;
    if (!input->left)
        return AVERROR_EOF;
    int n = FFMIN(size, input->left);
    memcpy(buf, input->data, n);
    input->data += n;
    input->left -= n;
    return n;
}

static void header(const FFInputFormat *format, const uint8_t *data, int size)
{
    Input input = { data, size };
    AVFormatContext *s = avformat_alloc_context();
    AVIOContext *io = avio_alloc_context(av_malloc(64), 64, 0, &input, read_bytes, NULL, NULL);
    s->pb = io;
    int ret = format->read_header(s);
    printf("return=%d streams=%u io=%" PRId64, ret, s->nb_streams, avio_tell(io));
    if (s->nb_streams) {
        AVStream *st = s->streams[0];
        const AVCodecParameters *p = st->codecpar;
        printf(" codec=%d type=%d rate=%d tag=%08x order=%d channels=%d mask=%016" PRIx64
               " parsing=%d ticks=%d/%d wrap=%d", p->codec_id, p->codec_type, p->sample_rate,
               p->codec_tag, p->ch_layout.order, p->ch_layout.nb_channels, p->ch_layout.u.mask,
               ffstream(st)->need_parsing, st->time_base.num, st->time_base.den, st->pts_wrap_bits);
    }
    putchar('\n');
    s->pb = NULL;
    avformat_free_context(s);
    av_freep(&io->buffer);
    avio_context_free(&io);
}

static uint64_t ns(void)
{
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC_RAW, &now);
    return (uint64_t)now.tv_sec * UINT64_C(1000000000) + now.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 5)
        return 2;
    const AVInputFormat *fmt = av_find_input_format(argv[2]);
    if (!fmt)
        return 3;
    const FFInputFormat *registered = ffifmt(fmt);
    FILE *f = fopen(argv[3], "rb");
    if (!f || fseek(f, 0, SEEK_END))
        return 4;
    int size = ftell(f);
    rewind(f);
    uint8_t *data = av_mallocz(size + AVPROBE_PADDING_SIZE);
    if (fread(data, 1, size, f) != (size_t)size)
        return 5;
    fclose(f);
    if (!strcmp(argv[1], "header")) {
        header(registered, data, size);
    } else {
        AVProbeData p = { .filename = "", .buf = data, .buf_size = size };
        unsigned loops = strtoul(argv[4], NULL, 10);
        int score = registered->read_probe(&p);
        uint64_t sum = 0;
        uint64_t start = ns();
        for (unsigned i = 0; i < loops; ++i)
            sum += registered->read_probe(&p);
        uint64_t elapsed = ns() - start;
        if (sum != (uint64_t)score * loops)
            return 6;
        printf("%d %" PRIu64 " %u %" PRIu64 "\n", score, sum, loops, elapsed);
    }
    av_free(data);
    return 0;
}
