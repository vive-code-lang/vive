/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/avio.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/avassert.h"

typedef struct History {
    int shape, calls, interrupts, stop;
} History;

static int interrupt(void *opaque)
{
    History *h = opaque;
    return ++h->interrupts == h->stop;
}

static int add_stream(AVFormatContext *s, int audio, int incomplete)
{
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st) return AVERROR(ENOMEM);
    AVCodecParameters *par = st->codecpar;
    if (audio) {
        par->codec_type = AVMEDIA_TYPE_AUDIO;
        par->codec_id = AV_CODEC_ID_PCM_S16LE;
        par->sample_rate = incomplete ? 0 : 48000;
        par->format = AV_SAMPLE_FMT_S16;
        av_channel_layout_default(&par->ch_layout, 1);
        avpriv_set_pts_info(st, 33, 1, 48000);
    } else {
        par->codec_type = AVMEDIA_TYPE_VIDEO;
        par->codec_id = AV_CODEC_ID_RAWVIDEO;
        par->format = AV_PIX_FMT_GRAY8;
        par->width = incomplete ? 0 : 8;
        par->height = 8;
        par->color_range = AVCOL_RANGE_JPEG;
        par->color_primaries = AVCOL_PRI_BT2020;
        avpriv_set_pts_info(st, 33, 1, 1000);
    }
    return 0;
}

static int scripted_header(AVFormatContext *s)
{
    History *h = s->opaque;
    s->ctx_flags |= AVFMTCTX_NOHEADER;
    return add_stream(s, h->shape & 1, h->shape & 4);
}

static int scripted_read(AVFormatContext *s, AVPacket *p)
{
    History *h = s->opaque;
    int n = h->calls++;
    if (n == 1) return AVERROR(EAGAIN);
    if (n == 2 && (h->shape & 2)) {
        int err = add_stream(s, !(h->shape & 1), 0);
        if (err < 0) return err;
    }
    if (n == 4 && (h->shape & 4)) return AVERROR(EIO);
    if (n >= 13) return AVERROR_EOF;
    int err = av_new_packet(p, 64);
    if (err < 0) return err;
    for (int i = 0; i < p->size; i++) p->data[i] = 9 * n + i;
    p->stream_index = n % s->nb_streams;
    p->flags = AV_PKT_FLAG_KEY;
    p->dts = n == 3 ? AV_NOPTS_VALUE : n == 6 ? 0 : n == 10 ? 980000 : n * 120;
    p->pts = n * 120 + 1;
    p->duration = 32;
    p->pos = n;
    return 0;
}

static const FFInputFormat scripted = {
    .p.name = "scripted", .p.flags = AVFMT_NOFILE, .read_header = scripted_header,
    .read_packet = scripted_read,
};

static int empty(void *opaque, uint8_t *buf, int length) { return AVERROR_EOF; }

static void bytes(const uint8_t *data, int size)
{
    printf(" %d ", size);
    for (int i = 0; i < size; i++) printf("%02x", data[i]);
}

static void metadata(const AVDictionary *dict)
{
    for (const AVDictionaryEntry *e = NULL; (e = av_dict_iterate(dict, e));) {
        printf(" %s=%s", e->key, e->value);
    }
}

static void describe(AVFormatContext *s, int status)
{
    printf("info %d %d %"PRId64" %"PRId64" %"PRId64" %d %d %u %u\n", status, s->nb_streams,
           s->start_time, s->duration, s->bit_rate, s->duration_estimation_method,
           s->event_flags, s->nb_programs, s->nb_chapters);
    for (unsigned i = 0; i < s->nb_streams; i++) {
        AVStream *st = s->streams[i];
        AVCodecParameters *p = st->codecpar;
        FFStream *sti = ffstream(st);
        printf("stream %u %d %d %u %d %d %d %d %d %d %d %d %d %d %d %d %d %d "
               "%"PRId64" %"PRId64" %"PRId64" %d %d %d %d %d %d %d %d %d %d",
               i, p->codec_type, p->codec_id, p->codec_tag, p->width, p->height, p->format,
               p->sample_rate, p->ch_layout.nb_channels, p->bits_per_coded_sample,
               p->color_range, p->color_primaries, p->color_trc, p->color_space, p->chroma_location,
               st->disposition, st->time_base.num, st->time_base.den, st->start_time, st->duration, st->nb_frames,
               st->r_frame_rate.num, st->r_frame_rate.den, st->avg_frame_rate.num, st->avg_frame_rate.den,
               st->sample_aspect_ratio.num, st->sample_aspect_ratio.den, sti->codec_info_nb_frames,
               sti->nb_decoded_frames, !!sti->info, !!sti->extract_extradata.bsf);
        bytes(p->extradata, p->extradata_size);
        for (int j = 0; j < p->nb_coded_side_data; j++) {
            printf(" side %d", p->coded_side_data[j].type);
            bytes(p->coded_side_data[j].data, p->coded_side_data[j].size);
        }
        metadata(st->metadata);
        putchar('\n');
    }
    for (unsigned i = 0; i < s->nb_programs; i++) {
        const AVProgram *pr = s->programs[i];
        printf("program %d %"PRId64" %"PRId64, pr->id, pr->start_time, pr->end_time);
        for (unsigned j = 0; j < pr->nb_stream_indexes; j++) printf(" %u", pr->stream_index[j]);
        putchar('\n');
    }
    for (unsigned i = 0; i < s->nb_chapters; i++) {
        const AVChapter *c = s->chapters[i];
        printf("chapter %"PRId64" %d %d %"PRId64" %"PRId64, c->id, c->time_base.num, c->time_base.den,
               c->start, c->end);
        metadata(c->metadata);
        putchar('\n');
    }
}

static void packets(AVFormatContext *s)
{
    AVPacket *p = av_packet_alloc();
    for (int i = 0; i < 7; i++) {
        int err = av_read_frame(s, p);
        printf("read %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d", err, p->stream_index,
               p->pts, p->dts, p->duration, p->pos, p->flags);
        bytes(p->data, p->size);
        for (int j = 0; j < p->side_data_elems; j++) {
            printf(" side %d", p->side_data[j].type);
            bytes(p->side_data[j].data, p->side_data[j].size);
        }
        putchar('\n');
        av_packet_unref(p);
        if (err < 0 && err != AVERROR(EAGAIN)) break;
    }
    av_packet_free(&p);
}

static int history(const char *file, int shape, int mode)
{
    History h = { .shape = shape, .stop = mode == 3 ? 4 : -1 };
    AVFormatContext *s = avformat_alloc_context();
    AVIOContext *io = NULL;
    if (!file) {
        io = avio_alloc_context(av_malloc(128), 128, 0, NULL, empty, NULL, NULL);
        av_assert0(io);
        s->pb = io;
        s->opaque = &h;
        s->interrupt_callback = (AVIOInterruptCB){interrupt, &h};
    }
    int e = avformat_open_input(&s, file ? file : "scripted", file ? NULL : &scripted.p, NULL);
    printf("history %d %d %d\n", shape, mode, e);
    if (e < 0) return e;
    const unsigned original = s->nb_streams;
    AVDictionary **opts = av_calloc(original + 1, sizeof(*opts));
    for (unsigned i = 0; i < original; i++) {
        av_dict_set(&opts[i], "not_a_decoder_option", "retain", 0);
        av_dict_set(&opts[i], "threads", "3", 0);
    }
    if (mode == 1) { s->probesize = 48; s->flags |= AVFMT_FLAG_NOBUFFER; }
    if (mode == 2) { s->flags |= AVFMT_FLAG_NOPARSE; s->max_analyze_duration = 500; }
    if (mode == 4) { s->codec_whitelist = av_strdup("pcm_s16le"); s->fps_probe_size = 0; }
    if (mode == 5) s->probesize = 0;
    if (mode == 6) av_max_alloc(1);
    e = avformat_find_stream_info(s, mode & 1 ? NULL : opts);
    if (mode == 6) av_max_alloc(SIZE_MAX);
    describe(s, e);
    for (unsigned i = 0; i < original; i++) {
        printf("options %u", i); metadata(opts[i]); putchar('\n'); av_dict_free(&opts[i]);
    }
    av_free(opts);
    printf("callbacks %d %d\n", h.calls, h.interrupts);
    if (e >= 0 || file) packets(s);
    avformat_close_input(&s);
    if (io) { av_freep(&io->buffer); avio_context_free(&io); }
    return 0;
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc > 1) {
        int mode = argc > 2 ? atoi(argv[2]) : 0;
        return history(argv[1], 0, mode) < 0;
    } else {
        for (int shape = 0; shape < 8; shape++)
            for (int mode = 0; mode <= 6; mode++) {
                if (history(NULL, shape, mode) < 0) return 1;
            }
    }
}
