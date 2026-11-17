/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "vive_dash_timeline.h"

bool ff_vive_dash_row(uint64_t rep, uint64_t index, uint64_t *start, uint64_t *duration, uint64_t *repeat)
{
    const struct timeline *t = ((struct representation *)(uintptr_t)rep)->timelines[index];
    *start = t->starttime;
    *duration = t->duration;
    *repeat = t->repeat;
    return true;
}

bool ff_vive_dash_now(uint64_t context, uint64_t *seconds)
{
    *seconds = get_current_time_in_sec();
    return true;
}

bool ff_vive_dash_rescale(uint64_t numerator, uint64_t denominator, uint64_t *result)
{
    *result = av_rescale_rnd(1, numerator, denominator, AV_ROUND_UP);
    return true;
}

bool ff_vive_dash_mode(uint64_t ref, uint64_t kind, uint64_t rep)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)ref;
    struct representation *r = (struct representation *)(uintptr_t)rep;
    switch (kind) {
    case 0: av_log(s, AV_LOG_TRACE, "in n_fragments mode\n"); break;
    case 1: av_log(s, AV_LOG_TRACE, "in n_timelines mode\n"); break;
    case 2:
        av_log(s, AV_LOG_TRACE, "in fragment_duration mode fragment_timescale = %"PRId64
               ", presentation_timeoffset = %"PRId64"\n", r->fragment_timescale, r->presentation_timeoffset);
        break;
    case 3: av_log(s, AV_LOG_TRACE, "in live mode\n"); break;
    }
    return true;
}

static int64_t get_segment_start_time_based_on_timeline(struct representation *r, int64_t seq)
{
    uint64_t t;
    av_assert0(vive_dash_timeline_start((uintptr_t)r, r->n_timelines, seq, &t));
    return t;
}

static int64_t calc_next_seg_no_from_timelines(struct representation *r, int64_t time)
{
    uint64_t seq;
    av_assert0(vive_dash_timeline_next((uintptr_t)r, r->n_timelines, time, &seq));
    return seq;
}

static int64_t calc_cur_seg_no(AVFormatContext *s, struct representation *r)
{
    DASHContext *c = s->priv_data;
    uint64_t seq;
    av_assert0(vive_dash_timeline_current((uintptr_t)s, (uintptr_t)r, c->is_live, r->n_fragments,
               r->n_timelines, r->first_seq_no, r->fragment_timescale, r->fragment_duration,
               r->presentation_timeoffset, c->availability_start_time, c->publish_time,
               c->suggested_presentation_delay, c->time_shift_buffer_depth, c->min_buffer_time, &seq));
    return seq;
}

static int64_t calc_min_seg_no(AVFormatContext *s, struct representation *r)
{
    DASHContext *c = s->priv_data;
    uint64_t seq;
    av_assert0(vive_dash_timeline_minimum((uintptr_t)s, (uintptr_t)r, c->is_live, r->first_seq_no,
               r->fragment_timescale, r->fragment_duration, c->availability_start_time,
               c->time_shift_buffer_depth, &seq));
    return seq;
}

static int64_t calc_max_seg_no(struct representation *r, DASHContext *c)
{
    uint64_t seq;
    av_assert0(vive_dash_timeline_maximum((uintptr_t)r, c->is_live, r->n_fragments,
               r->n_timelines, r->first_seq_no, r->fragment_timescale, r->fragment_duration,
               c->availability_start_time, c->period_duration, c->media_presentation_duration, &seq));
    return seq;
}

static int parse_manifest_segmenttimeline(AVFormatContext *s, struct representation *rep, xmlNodePtr node)
{
    struct timeline *t;
    int ret;
    if (av_strcasecmp(node->name, "S"))
        return 0;
    t = av_mallocz(sizeof(*t));
    if (!t)
        return AVERROR(ENOMEM);
    for (xmlAttrPtr attr = node->properties; attr; attr = attr->next) {
        xmlChar *value = xmlGetProp(node, attr->name);
        uint64_t field, number;
        if (!value) {
            av_log(s, AV_LOG_WARNING, "parse_manifest_segmenttimeline attr->name = %s val is NULL\n", attr->name);
            continue;
        }
        av_assert0(vive_dash_timeline_parse_field(attr->name, xmlStrlen(attr->name), value,
                                                  xmlStrlen(value), &field, &number));
        switch (field) {
        case 1: t->starttime = number; break;
        case 2: t->repeat = number; break;
        case 3: t->duration = number; break;
        }
        xmlFree(value);
    }
    ret = av_dynarray_add_nofree(&rep->timelines, &rep->n_timelines, t);
    if (ret < 0)
        av_free(t);
    return ret;
}
