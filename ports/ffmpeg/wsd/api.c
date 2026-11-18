/* Exercise public demuxer state across registered header and packet callbacks. */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

enum { PLAIN, IO_ERROR, MEMORY, GEOMETRY, SWITCH_IO, SEEKABLE };
typedef struct Source Source;
typedef struct {
    AVFormatContext *s;
    AVIOContext *peer;
    unsigned action, mark, value, armed;
} Callback;
struct Source {
    Callback *cb;
    unsigned role, size, at, quantum, reads, seeks;
    const uint8_t *bytes;
};

static void cross(Source *src)
{
    Callback *cb = src->cb;
    if (!cb->armed || src->role || src->at < cb->mark)
        return;
    cb->armed = 0;
    AVFormatContext *s = cb->s;
    if (cb->action == MEMORY) {
        av_max_alloc(cb->value);
    } else if (cb->action == GEOMETRY && s->nb_streams) {
        AVCodecParameters *par = s->streams[0]->codecpar;
        par->sample_rate = 23456;
        par->block_align = 19;
        par->ch_layout.nb_channels = 1;
    } else if (cb->action == SWITCH_IO) {
        s->pb = cb->peer;
    } else if (cb->action == SEEKABLE) {
        s->pb->seekable ^= AVIO_SEEKABLE_NORMAL;
    }
}

static int read_some(void *opaque, uint8_t *data, int size)
{
    Source *src = opaque;
    src->reads++;
    cross(src);
    if (!src->role && src->cb->action == IO_ERROR && src->at >= src->cb->mark)
        return AVERROR(EIO);
    unsigned n = FFMIN(FFMIN(src->quantum, size), src->size - src->at);
    if (!src->role && src->cb->armed && src->at < src->cb->mark)
        n = FFMIN(n, src->cb->mark - src->at);
    if (!n) return AVERROR_EOF;
    memcpy(data, src->bytes + src->at, n);
    src->at += n;
    return n;
}

static int64_t seek_some(void *opaque, int64_t pos, int flags)
{
    Source *src = opaque;
    src->seeks++;
    if (flags == AVSEEK_SIZE) return src->size;
    if ((flags & ~AVSEEK_FORCE) != SEEK_SET || pos < 0 || pos > src->size)
        return AVERROR(EINVAL);
    return src->at = pos;
}

static uint32_t word(const uint8_t *p, int i) { return AV_RL32(p + 4*i); }

static void probe(const FFInputFormat *fmt, uint8_t *bytes, unsigned size)
{
    AVProbeData p = { .filename = "", .buf = bytes };
    for (unsigned length = 0; length <= size; length++) {
        p.buf_size = length;
        printf("probe %u %d ", length, fmt->read_probe(&p));
        for (unsigned i = 0; i < size; i++) {
            for (unsigned bit = 0; bit < 8; bit++) {
                bytes[i] ^= 1U << bit;
                printf("%d,", fmt->read_probe(&p));
                bytes[i] ^= 1U << bit;
            }
        }
        putchar('\n');
    }
}

static void inspect(const uint8_t *spec, uint8_t *bytes)
{
    const char *name = word(spec, 0) ? "wsd" : "dsf";
    const FFInputFormat *fmt = ffifmt(av_find_input_format(name));
    unsigned size = word(spec, 1), seek = word(spec, 2), quantum = word(spec, 3);
    if (word(spec, 7) == UINT_MAX) {
        probe(fmt, bytes, size);
        return;
    }
    AVFormatContext *s = avformat_alloc_context();
    Callback cb = { .s = s, .action = word(spec, 4), .mark = word(spec, 5),
                    .value = word(spec, 6), .armed = 1 };
    Source src[2] = { {&cb, 0, size, 0, quantum, 0, 0, bytes},
                      {&cb, 1, size, 0, quantum, 0, 0, bytes} };
    AVIOContext *io[2];
    for (int k = 0; k < 2; k++) {
        io[k] = avio_alloc_context(av_malloc(1), 1, 0, &src[k], read_some, NULL, seek ? seek_some : NULL);
        io[k]->direct = 1;
    }
    cb.peer = io[1];
    s->iformat = &fmt->p;
    s->pb = io[0];
    s->flags |= AVFMT_FLAG_CUSTOM_IO;
    s->priv_data = av_mallocz(fmt->priv_data_size);
    if (fmt->p.priv_class) {
        *(const AVClass **)s->priv_data = fmt->p.priv_class;
        av_opt_set_defaults(s->priv_data);
    }
    if (cb.action == MEMORY && cb.mark == UINT_MAX) av_max_alloc(cb.value);
    int ret = fmt->read_header(s);
    av_max_alloc(INT_MAX);
    printf("header %d %u %u %d\n", ret, s->nb_streams, s->nb_chapters, !!cb.armed);
    for (unsigned k = 0; k < s->nb_streams; k++) {
        AVStream *st = s->streams[k];
        AVCodecParameters *p = st->codecpar;
        printf("stream %d %d %d %d %d %"PRIu64" %d %d %"PRId64" %d/%d\n",
               st->index, p->codec_type, p->codec_id, p->ch_layout.order, p->ch_layout.nb_channels,
               p->ch_layout.order == AV_CHANNEL_ORDER_NATIVE ? p->ch_layout.u.mask : UINT64_C(0),
               p->sample_rate, p->block_align, p->bit_rate, st->time_base.num, st->time_base.den);
    }
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(s->metadata, e))) {
        printf("tag %s ", e->key);
        for (const unsigned char *p = (const unsigned char *)e->value; *p; p++) printf("%02x", *p);
        putchar('\n');
    }
    if (ret >= 0 && word(spec, 7)) {
        ffformatcontext(s)->data_offset = avio_tell(s->pb);
        AVPacket *pkt = av_packet_alloc();
        for (unsigned i = 0; i < word(spec, 7); i++) {
            ret = fmt->read_packet(s, pkt);
            av_max_alloc(INT_MAX);
            printf("packet %d %d %d %"PRId64" %"PRId64" %"PRId64"\n", ret,
                   pkt->size, pkt->stream_index, pkt->pos, pkt->pts, pkt->duration);
            if (ret >= 0) {
                for (int j = 0; j < pkt->size; j++) printf("%02x", pkt->data[j]);
                putchar('\n');
            }
            av_packet_unref(pkt);
            if (ret < 0) break;
        }
        av_packet_free(&pkt);
    }
    printf("io %d",s->pb==io[1]);
    for (int k=0;k<2;k++)
        printf(" %u %u %u %"PRId64" %d %d",src[k].at,src[k].reads,src[k].seeks,
               avio_tell(io[k]),io[k]->error,io[k]->eof_reached);
    puts("");
    av_max_alloc(INT_MAX);
    avformat_free_context(s);
    for (int k=0;k<2;k++) { av_freep(&io[k]->buffer); avio_context_free(&io[k]); }
}

int main(void)
{
    uint8_t spec[32];
    unsigned id = 0;
    av_log_set_level(AV_LOG_QUIET);
    while (fread(spec,1,sizeof(spec),stdin)==sizeof(spec)) {
        unsigned n=word(spec,1);
        uint8_t *raw=av_mallocz((size_t)n+AVPROBE_PADDING_SIZE);
        if (fread(raw,1,n,stdin)!=n) return 1;
        printf("case %u\n",id++);
        inspect(spec,raw);
        av_free(raw);
    }
    return ferror(stdin) != 0;
}
