/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavformat/avformat.h"
#include "libavformat/avio_internal.h"
#include "libavformat/demux.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int fault;
int mlpf_test_seekback(AVIOContext *pb, int64_t n)
{
    if (fault == 2) av_max_alloc(1);
    int rc = ffio_ensure_seekback(pb, n);
    if (fault == 2) av_max_alloc(INT_MAX);
    return rc;
}
typedef struct Input { const uint8_t *data; int size, pos, reads, quantum; } Input;
static int read_input(void *p, uint8_t *dst, int requested)
{
    Input *in = p;
    in->reads++;
    int n = FFMIN(requested, FFMIN(in->quantum, in->size - in->pos));
    if (!n) return AVERROR_EOF;
    memcpy(dst, in->data + in->pos, n);
    in->pos += n;
    return n;
}
int main(int argc, char **argv)
{
    const char *names[] = {"mlp", "truehd"};
    uint8_t field[4];
    while (fread(field, 1, 4, stdin) == 4) {
        int n = AV_RB32(field);
        uint8_t *data = av_mallocz((size_t)n + AVPROBE_PADDING_SIZE);
        if (!data || fread(data, 1, n, stdin) != n) return 2;
        for (unsigned i=0; i<2; i++) {
            const AVInputFormat *f = av_find_input_format(names[i]);
            if (!f) return 2;
            if (argc == 1) {
                AVProbeData probe = {.buf=data, .buf_size=n, .filename="input.bin"};
                printf("%d ", ffifmt(f)->read_probe(&probe));
                continue;
            }
            AVFormatContext *s = avformat_alloc_context();
            Input input = {data,n,0,0,atoi(argv[2])};
            fault = atoi(argv[1]);
            s->pb = avio_alloc_context(av_malloc(3), 3, 0, &input, read_input, NULL, NULL);
            s->iformat = f;
            if (fault == 1) av_max_alloc(1);
            int rc = ffifmt(f)->read_header(s);
            if (fault == 1) av_max_alloc(INT_MAX);
            printf("%d %u %lld %d %d",rc,s->nb_streams,(long long)avio_tell(s->pb),input.reads,s->pb->error);
            if (s->nb_streams) {
                AVStream *st=s->streams[0];
                printf(" %d %d %d",st->pts_wrap_bits,st->time_base.num,st->time_base.den);
            }
            printf(" / ");
            av_freep(&s->pb->buffer); avio_context_free(&s->pb); avformat_free_context(s);
        }
        putchar('\n'); av_free(data);
    }
    return ferror(stdin) || ferror(stdout);
}
