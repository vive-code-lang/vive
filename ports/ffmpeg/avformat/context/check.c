/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavutil/opt.h"

static unsigned names(const AVClass *class)
{
    void *iter = NULL;
    const AVClass *child;
    unsigned count = 0;
    while ((child = av_opt_child_class_iterate(class, &iter))) {
        printf("class %u %s\n", count, child->class_name);
        ++count;
    }
    return count;
}

static int context(int input)
{
    AVFormatContext *s = avformat_alloc_context(), *other = avformat_alloc_context();
    if (!s || !other) return 1;
    const AVClass *cl = avformat_get_class();
    if (input) s->iformat = av_find_input_format("wav");
    else s->oformat = av_guess_format("wav", NULL, NULL);
    if (!s->iformat && !s->oformat) return 2;
    printf("format %d %s %d\n", input, cl->item_name(s), cl->get_category(s));
    void *priv = s->priv_data;
    s->priv_data = s;
    void *child = av_opt_child_next(s, NULL);
    printf("private %d\n", child == s);
    s->priv_data = priv;
    if (avio_open_dyn_buf(&s->pb) < 0) return 3;
    child = av_opt_child_next(s, NULL);
    printf("io %d %d\n", child == s->pb, av_opt_child_next(s, child) == NULL);
    AVStream *streams[3];
    for (int i = 0; i < 3; ++i) {
        AVStream *st = streams[i] = avformat_new_stream(s, NULL);
        if (!st) return 4;
        printf("stream %d %d/%d %d/%d %lld %lld %d\n", st->index, st->time_base.num,
               st->time_base.den, st->sample_aspect_ratio.num, st->sample_aspect_ratio.den,
               (long long)st->start_time, (long long)st->duration, st->codecpar->codec_type);
    }
    s->max_streams = 3;
    printf("limit %d %u\n", avformat_new_stream(s, NULL) == NULL, s->nb_streams);
    AVStream *foreign = avformat_new_stream(other, NULL);
    if (!foreign) return 5;
    for (unsigned type = 0; type <= AV_STREAM_GROUP_PARAMS_LCEVC + 1; ++type) {
        AVDictionary *opts = NULL;
        av_dict_set(&opts, "id", "37", 0);
        av_dict_set(&opts, "not_a_property", "still-here", 0);
        AVStreamGroup *g = avformat_stream_group_create(s, type, &opts);
        printf("group %u %d %u %d\n", type, !!g, s->nb_stream_groups, av_dict_count(opts));
        if (g) {
            int a = avformat_stream_group_add_stream(g, streams[2]);
            int b = avformat_stream_group_add_stream(g, streams[0]);
            int c = avformat_stream_group_add_stream(g, streams[2]);
            int d = avformat_stream_group_add_stream(g, foreign);
            const AVClass **parameter = av_opt_child_next(g, NULL);
            printf("member %u %lld %d %d %d %d %u %d %d %s %d\n", g->index,(long long)g->id,
                   a,b,c,d,g->nb_streams,g->streams[0]->index,g->streams[1]->index,
                   parameter ? (*parameter)->class_name : "none", av_opt_child_next(g, parameter) == NULL);
        }
        av_dict_free(&opts);
    }
    AVStreamGroup *bad;
    AVDictionary *invalid = NULL;
    av_dict_set(&invalid, "id", "not-an-integer", 0);
    bad = avformat_stream_group_create(s, AV_STREAM_GROUP_PARAMS_TILE_GRID, &invalid);
    printf("bad option %d %u\n", !!bad, s->nb_stream_groups);
    av_dict_free(&invalid);
    uint8_t *buf;
    avio_close_dyn_buf(s->pb, &buf);
    s->pb = NULL;
    av_free(buf);
    avformat_free_context(other);
    avformat_free_context(s);
    return 0;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    unsigned format_classes = names(avformat_get_class());
    unsigned group_classes = names(av_stream_group_get_class());
    printf("class totals %u %u\n", format_classes, group_classes);
    for (unsigned bit = 0; bit < 32; ++bit) {
        int flag = (int)(UINT32_C(1) << bit);
        const char *solo = av_disposition_to_string(flag), *combo = av_disposition_to_string(flag | 2);
        printf("mask %u %s %s %d\n", bit, solo ? solo : "-", combo ? combo : "-", solo ? av_disposition_from_string(solo) : -1);
    }
    printf("invalid %d %d\n", av_disposition_from_string("not-an-ffmpeg-flag"), av_disposition_to_string(0) == NULL);
    int a = context(0);
    return a ? a : context(1);
}
