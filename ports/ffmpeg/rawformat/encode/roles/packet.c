/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavformat/mux.h"
#include "libavformat/rawenc.h"
#include "libavutil/mem.h"

/* The buffer reference in each slot deliberately outlives both format contexts. */
typedef struct Held {
    AVPacket *pkt;
    uint8_t *original;
} Held;

typedef struct Sink {
    int calls, fail;
    const uint8_t *source;
    int source_size;
} Sink;

static int write_bytes(void *opaque, const uint8_t *data, int size)
{
    Sink *io = opaque;
    int alias = data == io->source || (io->source_size > 0 && data == io->source + 1);
    fprintf(stderr, "avio %d %d %d\n", ++io->calls, size, alias);
    if (io->fail == io->calls) return AVERROR(ENOSPC);
    return fwrite(data, 1, size, stdout) == (size_t)size ? size : AVERROR(EIO);
}

static void free_output(AVFormatContext *out)
{
    av_freep(&out->pb->buffer);
    avio_context_free(&out->pb);
    avformat_free_context(out);
}

static void retained(const Held *h)
{
    if (h->pkt->size && memcmp(h->pkt->data, h->original, h->pkt->size)) abort();
}

int main(int argc, char **argv)
{
    if (argc != 9) return 2;
    const char *name = argv[1], *demux = argv[2], *file = argv[3], *opts = argv[4], *mode = argv[5];
    int direct = atoi(argv[6]), fail = atoi(argv[7]), limit = atoi(argv[8]);
    AVDictionary *options = NULL;
    AVFormatContext *in = NULL, *out = NULL;
    const AVInputFormat *fmt = *demux ? av_find_input_format(demux) : NULL;
    av_log_set_level(AV_LOG_QUIET);
    if (*opts && av_dict_parse_string(&options, opts, "=", ":", 0) < 0) return 2;
    if (avformat_open_input(&in, file, fmt, &options) < 0 || av_dict_count(options)) return 3;
    av_dict_free(&options);
    if (avformat_find_stream_info(in, NULL) < 0 || avformat_alloc_output_context2(&out, NULL, name, NULL) < 0) return 4;
    const FFOutputFormat *reg = ffofmt(out->oformat);
    if (reg->write_packet != ff_raw_write_packet || reg->init || reg->write_header ||
        reg->write_trailer || reg->check_bitstream || reg->interleave_packet ||
        reg->query_codec || reg->get_output_timestamp || reg->control_message ||
        reg->write_uncoded_frame || reg->get_device_list || reg->deinit) return 5;
    enum AVCodecID expected = out->oformat->video_codec ? out->oformat->video_codec : out->oformat->audio_codec;
    unsigned idx = 0;
    while (idx < in->nb_streams && in->streams[idx]->codecpar->codec_id != expected) ++idx;
    if (idx == in->nb_streams) return 6;
    AVStream *source = in->streams[idx], *st = avformat_new_stream(out, NULL);
    if (!st || avcodec_parameters_copy(st->codecpar, source->codecpar) < 0) return 7;
    st->time_base = source->time_base;
    if (!strcmp(mode, "wrong")) {
        st->codecpar->codec_id = expected == AV_CODEC_ID_PCM_S16LE ? AV_CODEC_ID_MP3 : AV_CODEC_ID_PCM_S16LE;
        st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
        st->codecpar->sample_rate = 8000;
        if (!st->codecpar->ch_layout.nb_channels) av_channel_layout_default(&st->codecpar->ch_layout, 1);
    }
    Sink io = { .fail = fail };
    int buffer_size = direct ? 17 : 1048576;
    out->flags |= AVFMT_FLAG_CUSTOM_IO;
    out->pb = avio_alloc_context(av_malloc(buffer_size), buffer_size, 1, &io, NULL, write_bytes, NULL);
    if (!out->pb) return 8;
    out->pb->direct = direct;
    /* AVIO buffering must survive a successful write for the deferred-error case. */
    out->flush_packets = direct ? 1 : 0;
    int header = avformat_write_header(out, NULL);
    fprintf(stderr, "header %d %s %d/%d %d/%d\n", header, avcodec_get_name(expected),
            source->time_base.num, source->time_base.den, st->time_base.num, st->time_base.den);
    if (!strcmp(mode, "wrong")) {
        avformat_close_input(&in); free_output(out); return header < 0 ? 0 : 9;
    }
    if (header < 0) return 10;
    Held *slots = av_calloc(limit + 1, sizeof(*slots));
    AVPacket *p = av_packet_alloc();
    int used = 0, pis = 0, last = 0;
    /* Pass a real empty AVPacket to the registered callback without creating
       an artificial codec payload or changing the following packet's clock. */
    if (av_new_packet(p, 0) < 0) return 11;
    int empty = reg->write_packet(out, p);
    fprintf(stderr, "empty %d %d\n", empty, out->pb->error);
    av_packet_unref(p);
    while (used < limit && (last = av_read_frame(in, p)) >= 0) {
        if (p->stream_index != (int)idx) { av_packet_unref(p); continue; }
        p->stream_index = 0;
        av_packet_rescale_ts(p, source->time_base, st->time_base);
        Held *h = &slots[used++];
        h->pkt = av_packet_clone(p);
        h->original = av_memdup(p->data, p->size);
        if (!h->pkt || (p->size && !h->original)) return 12;
        io.source = p->data; io.source_size = p->size;
        int bytes = p->size;
        int64_t pts = p->pts, dts = p->dts, dur = p->duration;
        int direct_callback = !strcmp(mode,"callback"), interleaved = !strcmp(mode,"interleaved");
        int result = !strcmp(mode,"expected") ? (fwrite(p->data,1,p->size,stdout) == (size_t)p->size ? 0 : AVERROR(EIO)) :
                     direct_callback ? reg->write_packet(out,p) :
                     interleaved ? av_interleaved_write_frame(out,p) : av_write_frame(out,p);
        if (interleaved ? (p->data != NULL || p->buf != NULL) :
                         (p->data != io.source || p->size != bytes || p->buf == NULL)) abort();
        retained(h);
        fprintf(stderr, "packet %d %d %"PRId64" %"PRId64" %"PRId64" %d %d\n",
                ++pis,bytes,pts,dts,dur,result,out->pb->error);
        io.source = NULL; io.source_size = 0;
        av_packet_unref(p);
        if (result < 0 || (direct_callback && out->pb->error)) break;
    }
    avformat_close_input(&in);
    int trailer = av_write_trailer(out);
    fprintf(stderr, "trailer %d %d %d\n",trailer,out->pb->error,io.calls);
    free_output(out); av_packet_free(&p);
    for (int i = 0; i < used; ++i) { retained(&slots[i]); av_packet_free(&slots[i].pkt); av_free(slots[i].original); }
    av_free(slots);
    fprintf(stderr, "held %d\n",used);
    return used ? 0 : 13;
}
