/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/dict.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

extern const FFInputFormat ff_wav_demuxer;

typedef struct Source {
    uint8_t *data;
    uint32_t len, pos, step, stop, alloc_at, max_alloc;
    unsigned size_calls, change_on_size;
    AVFormatContext *format;
} Source;

static AVFormatContext *change_on_warning;

static void change_layout(AVFormatContext *s)
{
    if (s && s->nb_streams) {
        AVChannelLayout *layout = &s->streams[0]->codecpar->ch_layout;
        av_channel_layout_uninit(layout);
        av_channel_layout_default(layout, 4);
        printf(" layout4");
    }
}

static int read_source(void *opaque, uint8_t *out, int bytes)
{
    Source *s = opaque;
    if (s->pos >= s->alloc_at)
        av_max_alloc(s->max_alloc);
    uint32_t n = FFMIN(s->step, bytes);
    n = FFMIN(n, s->len - s->pos);
    if (s->pos >= s->stop)
        return AVERROR(EIO);
    n = FFMIN(n, s->stop - s->pos);
    if (n == 0)
        return AVERROR_EOF;
    memcpy(out, s->data + s->pos, n);
    s->pos += n;
    printf(" r%u:%u", s->pos - n, n);
    return n;
}

static int64_t seek_source(void *opaque, int64_t pos, int whence)
{
    Source *s = opaque;
    printf(" s%d:%"PRId64, whence, pos);
    switch (whence) {
    case AVSEEK_SIZE:
        if (++s->size_calls == s->change_on_size)
            change_layout(s->format);
        return s->len;
    case SEEK_CUR: pos += s->pos; break;
    case SEEK_END: pos += s->len; break;
    case SEEK_SET: break;
    default: return AVERROR(EINVAL);
    }
    if (pos < 0 || pos > s->len)
        return AVERROR(EINVAL);
    return s->pos = pos;
}

static void bytes(const uint8_t *p, unsigned size)
{
    for (unsigned i = 0; i < size; i++)
        printf("%02x", p[i]);
}

static void dictionary(AVDictionary *d)
{
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(d, e))) {
        printf(" meta ");
        bytes((const uint8_t *)e->key, strlen(e->key));
        printf("=");
        bytes((const uint8_t *)e->value, strlen(e->value));
    }
}

static void trace_log(void *ctx, int level, const char *format, va_list args)
{
    if (change_on_warning && strstr(format, "ignoring wrong sample_count")) {
        change_layout(change_on_warning);
        change_on_warning = NULL;
    }
    if (level <= AV_LOG_WARNING) {
        printf(" log%d:", level);
        vprintf(format, args);
    }
}

static void observe(Source *source, unsigned seekable, unsigned start)
{
    const FFInputFormat *input = &ff_wav_demuxer;
    AVFormatContext *s = avformat_alloc_context();
    AVProbeData probe = { .filename = "", .buf = source->data + start,
                          .buf_size = source->len - start };
    source->format = s;
    source->change_on_size = (seekable >> 8);
    change_on_warning = seekable & 2 ? s : NULL;
    s->iformat = &input->p;
    s->priv_data = av_mallocz(input->priv_data_size);
    *(const AVClass **)s->priv_data = input->p.priv_class;
    av_opt_set_defaults(s->priv_data);
    s->pb = avio_alloc_context(av_malloc(37), 37, 0, source, read_source, NULL,
                               (seekable & 1) ? seek_source : NULL);
    avio_skip(s->pb, start);
    printf("probe %d", input->read_probe(&probe));
    int rc = input->read_header(s);
    change_on_warning = NULL;
    av_max_alloc(SIZE_MAX);
    printf("\nheader %d pos %"PRId64" error %d eof %d streams %u chapters %u",
           rc, avio_tell(s->pb), s->pb->error, s->pb->eof_reached, s->nb_streams, s->nb_chapters);
    dictionary(s->metadata);
    for (unsigned i = 0; i < s->nb_streams; i++) {
        AVStream *st = s->streams[i];
        FFStream *si = ffstream(st);
        AVCodecParameters *p = st->codecpar;
        printf("\nst %u %d %d %d %u %d %d %d %d %d %"PRId64" %d %d %d %"PRId64" %d/%d %d %d %d %d %d ",
               i, st->id, p->codec_type, p->codec_id, p->codec_tag, p->sample_rate, p->ch_layout.nb_channels,
               p->ch_layout.order, p->bits_per_coded_sample, p->block_align, p->bit_rate, p->width, p->height,
               st->pts_wrap_bits, st->duration, st->time_base.num, st->time_base.den, si->request_probe,
               si->probe_packets, si->need_parsing, st->disposition, p->extradata_size);
        /* SMV reserves four uninitialized bytes before validating the video header. */
        if (rc >= 0 || p->codec_id != AV_CODEC_ID_SMVJPEG)
            bytes(p->extradata, p->extradata_size);
        dictionary(st->metadata);
    }
    for (unsigned i = 0; i < s->nb_chapters; i++) {
        AVChapter *ch = s->chapters[i];
        printf("\nch %"PRId64" %"PRId64" %"PRId64" %d/%d", ch->id, ch->start, ch->end,
               ch->time_base.num, ch->time_base.den);
        dictionary(ch->metadata);
    }
    printf("\n");
    av_freep(&s->pb->buffer);
    avio_context_free(&s->pb);
    avformat_free_context(s);
}

int main(void)
{
    uint8_t h[28];
    av_log_set_callback(trace_log);
    for (unsigned i = 0; fread(h, 1, sizeof(h), stdin) == sizeof(h); i++) {
        Source s = { .len=AV_RL32(h), .step=AV_RL32(h+4), .stop=AV_RL32(h+8),
                     .alloc_at=AV_RL32(h+12), .max_alloc=AV_RL32(h+16) };
        s.data = av_mallocz(s.len + AVPROBE_PADDING_SIZE);
        if (!s.data || fread(s.data,1,s.len,stdin) != s.len)
            return 1;
        printf("case %u ", i);
        observe(&s, AV_RL32(h+20), AV_RL32(h+24));
        av_free(s.data);
    }
    return ferror(stdin);
}
