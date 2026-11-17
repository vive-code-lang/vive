/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included from libavfilter/vf_setparams.c after SetParamsContext. */
#include <vive_setparams.h>

static int vive_setparams_defaults(SetParamsContext *s, int field_only)
{
    uint64_t field, range, other;
    vive_setparams_init(field_only, s->field_mode, s->color_range, &field, &range, &other);
    s->field_mode = (int)field;
    s->color_range = (int)range;
    s->color_primaries = s->color_trc = s->colorspace = s->chroma_location = s->alpha_mode = (int)other;
    return 0;
}

static int vive_setparams_formats(const SetParamsContext *s, AVFilterFormatsConfig *out)
{
    AVFilterFormats **slots[] = { &out->color_spaces, &out->color_ranges, &out->alpha_modes };
    const int values[] = { s->colorspace, s->color_range, s->alpha_mode };
    uint64_t mask;
    vive_setparams_query(s->colorspace, s->color_range, s->alpha_mode, &mask);
    for (int i = 0; i < 3; ++i) {
        if (mask & (1u << i)) {
            int ret = ff_formats_ref(ff_make_formats_list_singleton(values[i]), slots[i]);
            if (ret < 0)
                return ret;
        }
    }
    return 0;
}

static void vive_setparams_metadata(const SetParamsContext *s, AVFrame *frame)
{
    uint64_t flags, range, primaries, trc, space, chroma, alpha;
    vive_setparams_frame(s->field_mode, frame->flags, AV_FRAME_FLAG_INTERLACED, AV_FRAME_FLAG_TOP_FIELD_FIRST,
                         s->color_range, frame->color_range, s->color_primaries, frame->color_primaries,
                         s->color_trc, frame->color_trc, s->colorspace, frame->colorspace,
                         s->chroma_location, frame->chroma_location, s->alpha_mode, frame->alpha_mode,
                         &flags, &range, &primaries, &trc, &space, &chroma, &alpha);
    frame->flags = (int)flags;
    frame->color_range = (int)range;
    frame->color_primaries = (int)primaries;
    frame->color_trc = (int)trc;
    frame->colorspace = (int)space;
    frame->chroma_location = (int)chroma;
    frame->alpha_mode = (int)alpha;
}
