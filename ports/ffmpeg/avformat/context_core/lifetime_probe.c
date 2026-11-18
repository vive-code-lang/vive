/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/packet_internal.h"
#include "libavformat/avformat_internal.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavformat/mux.h"
#include "libavutil/mem.h"

static AVFormatContext *observed;

static void require(int condition)
{
    if (!condition) exit(2);
}

static void released(void *label, uint8_t *data)
{
    printf("release %s streams=%u groups=%u programs=%u chapters=%u\n", (char *)label,
           observed->nb_streams, observed->nb_stream_groups, observed->nb_programs,
           observed->nb_chapters);
    av_free(data);
}

static void packet(AVPacket *pkt, const char *tag)
{
    uint8_t *storage = av_mallocz(5 + AV_INPUT_BUFFER_PADDING_SIZE);
    require(storage != NULL);
    memcpy(storage, "cover", 5);
    pkt->buf = av_buffer_create(storage, 5, released, (void *)tag, 0);
    require(pkt->buf != NULL);
    pkt->data = pkt->buf->data;
    pkt->size = 5;
    pkt->pts = 419;
}

static void queued(PacketList *list, const char *tag)
{
    AVPacket *p = av_packet_alloc();
    require(p != NULL);
    packet(p, tag);
    require(avpriv_packet_list_put(list, p, NULL, 0) == 0);
    av_packet_free(&p);
}

static AVFormatContext *input(void)
{
    AVFormatContext *s = avformat_alloc_context();
    require(s != NULL);
    s->iformat = av_find_input_format("wav");
    require(s->iformat != NULL);
    return s;
}

static void clone_case(int stage, int fail)
{
    AVFormatContext *src = input(), *dst = input();
    AVStream *st = avformat_new_stream(src, NULL);
    require(st && avformat_new_stream(dst, NULL));
    st->id = 921;
    st->time_base = (AVRational){3, 919};
    st->start_time = -291;
    st->duration = 4211;
    st->nb_frames = 441;
    st->disposition = AV_DISPOSITION_CAPTIONS;
    st->discard = AVDISCARD_NONREF;
    st->sample_aspect_ratio = (AVRational){17, 61};
    st->avg_frame_rate = (AVRational){2467, 29};
    st->event_flags = AVSTREAM_EVENT_FLAG_NEW_PACKETS;
    st->r_frame_rate = (AVRational){91, 37};
    st->pts_wrap_bits = 41;
    char *value = av_malloc(stage == 1 ? 65537 : 6);
    require(value != NULL);
    if (stage == 1) {
        memset(value, 'A', 65536);
        value[65536] = 0;
    } else {
        memcpy(value, "title", 6);
    }
    require(av_dict_set(&st->metadata, "track", value, AV_DICT_DONT_STRDUP_VAL) == 0);
    AVCodecParameters *par = st->codecpar;
    par->codec_type = AVMEDIA_TYPE_AUDIO;
    par->codec_id = AV_CODEC_ID_PCM_U8;
    par->sample_rate = 17001;
    par->extradata_size = stage == 2 ? 65536 : 11;
    par->extradata = av_mallocz(par->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE);
    require(par->extradata != NULL);
    par->extradata[0] = 197;
    packet(&st->attached_pic, "source-cover");
    if (stage == 3) {
        uint8_t *side = av_packet_new_side_data(&st->attached_pic, AV_PKT_DATA_STRINGS_METADATA, 65536);
        require(side != NULL);
        memset(side, 0x81, 65536);
    }

    observed = dst;
    printf("case clone stage=%d failure=%d\n", stage, fail);
    if (fail) {
        if (!stage) dst->max_streams = dst->nb_streams;
        else av_max_alloc(16384);
    }
    AVStream *d = ff_stream_clone(dst, st);
    av_max_alloc(SIZE_MAX);
    printf("clone=%d src=%u dst=%u cover_refs=%d\n", !!d, src->nb_streams, dst->nb_streams,
           av_buffer_get_ref_count(st->attached_pic.buf));
    require(!!d == !fail && dst->nb_streams == (fail ? 1 : 2));
    if (d) {
        const AVDictionaryEntry *tag = av_dict_get(d->metadata, "track", NULL, 0);
        require(tag != NULL);
        printf("public %d %d %d/%d %"PRId64" %"PRId64" %"PRId64" %x %d %d/%d %d/%d %x %d/%d %d\n",
               d->index, d->id, d->time_base.num, d->time_base.den, d->start_time, d->duration,
               d->nb_frames, d->disposition, d->discard, d->sample_aspect_ratio.num, d->sample_aspect_ratio.den,
               d->avg_frame_rate.num, d->avg_frame_rate.den, d->event_flags, d->r_frame_rate.num,
               d->r_frame_rate.den, d->pts_wrap_bits);
        printf("owners metadata=%zu:%d params=%d:%d:%d:%d picture=%d:%d:%d side=%d\n",
               strlen(tag->value), tag->value != value, d->codecpar != par, d->codecpar->extradata != par->extradata,
               d->codecpar->sample_rate, d->codecpar->extradata[0], d->attached_pic.data == st->attached_pic.data,
               d->attached_pic.buf != st->attached_pic.buf, d->attached_pic.size, d->attached_pic.side_data_elems);
        av_dict_set(&st->metadata, "track", "changed", 0);
        printf("original tag kept=%d\n", strcmp(tag->value, "changed") != 0);
        ff_remove_stream(dst, d);
    }
    printf("remaining %u cover_refs=%d\n", dst->nb_streams, av_buffer_get_ref_count(st->attached_pic.buf));
    avformat_free_context(dst);
    observed = src;
    avformat_free_context(src);
}

static void streams_and_groups(AVFormatContext *s)
{
    AVStream *first = avformat_new_stream(s, NULL);
    AVStream *last = avformat_new_stream(s, NULL);
    require(first && last);
    packet(&first->attached_pic, "first-stream");
    packet(&last->attached_pic, "removed-stream");
    ff_remove_stream(s, last);
    for (unsigned type = AV_STREAM_GROUP_PARAMS_NONE; type <= AV_STREAM_GROUP_PARAMS_LCEVC; ++type) {
        AVStreamGroup *g = avformat_stream_group_create(s, type, NULL);
        if (!g) continue;
        require(avformat_stream_group_add_stream(g, first) == 0);
        require(av_dict_set(&g->metadata, "group", "active", 0) == 0);
        if (type == AV_STREAM_GROUP_PARAMS_TILE_GRID) {
            AVStreamGroupTileGrid *grid = g->params.tile_grid;
            grid->nb_tiles = 1;
            grid->offsets = av_calloc(1, sizeof(*grid->offsets));
            require(grid->offsets && av_packet_side_data_new(&grid->coded_side_data, &grid->nb_coded_side_data,
                                                            AV_PKT_DATA_DISPLAYMATRIX, 9 * sizeof(int32_t), 0));
        }
        if (type == AV_STREAM_GROUP_PARAMS_LCEVC)
            ff_remove_stream_group(s, g);
    }
    printf("groups %u\n", s->nb_stream_groups);
    require(av_new_program(s, 202) != NULL);
    av_program_add_stream_index(s, 202, 0);
    require(av_dict_set(&s->programs[0]->metadata, "program", "misc", 0) == 0);
    s->chapters = av_calloc(2, sizeof(*s->chapters));
    require(s->chapters != NULL);
    for (unsigned i = 0; i < 2; ++i) {
        s->chapters[i] = av_mallocz(sizeof(*s->chapters[i]));
        require(s->chapters[i] != NULL);
        require(av_dict_set(&s->chapters[i]->metadata, "name", "chapter", 0) == 0);
        s->nb_chapters++;
    }
}

static void input_queues(void)
{
    puts("case input queues");
    AVFormatContext *s = input();
    FormatContextInternal *f = ff_fc_internal(s);
    observed = s;
    streams_and_groups(s);
    queued(&f->parse_queue, "flush-parse");
    queued(&f->fc.packet_buffer, "flush-buffer");
    queued(&f->raw_packet_buffer, "flush-raw");
    f->raw_packet_buffer_size = 12345;
    ff_flush_packet_queue(s);
    printf("flushed %d %d %d %d\n", !!f->parse_queue.head, !!f->fc.packet_buffer.head,
           !!f->raw_packet_buffer.head, f->raw_packet_buffer_size);
    packet(f->fc.pkt, "context-packet");
    packet(f->fc.parse_pkt, "context-parse-packet");
    queued(&f->fc.packet_buffer, "destroy-buffer");
    queued(&f->raw_packet_buffer, "destroy-raw");
    queued(&f->parse_queue, "destroy-parse");
    avformat_free_context(s);
}

static void deinit(AVFormatContext *s)
{
    printf("output deinit streams=%u groups=%u programs=%u chapters=%u\n",
           s->nb_streams, s->nb_stream_groups, s->nb_programs, s->nb_chapters);
}

static void output(int initialized)
{
    printf("case output ready=%d\n", initialized);
    const FFOutputFormat f = { .p.name = "fixture", .deinit = deinit };
    AVFormatContext *s = avformat_alloc_context();
    require(s != NULL);
    observed = s;
    s->oformat = &f.p;
    streams_and_groups(s);
    ff_fc_internal(s)->initialized = initialized;
    avformat_free_context(s);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc > 1 && !strcmp(argv[1], "partial-tile")) {
        AVStreamGroup *g = av_mallocz(sizeof(*g));
        require(g != NULL);
        g->type = AV_STREAM_GROUP_PARAMS_TILE_GRID;
        ff_free_stream_group(&g);
        require(!g);
        puts("unallocated tile payload released");
        return 0;
    }
    for (int n = 0; n < 4; ++n) {
        clone_case(n, 0);
        clone_case(n, 1);
    }
    input_queues();
    output(0);
    output(1);
    AVStream *st = NULL;
    AVStreamGroup *g = NULL;
    ff_free_stream(&st);
    ff_free_stream_group(&g);
    avformat_free_context(NULL);
    return 0;
}
