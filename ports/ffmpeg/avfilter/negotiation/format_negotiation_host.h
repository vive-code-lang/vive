/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FILTER_NEGOTIATION_HOST_H
#define VIVE_FILTER_NEGOTIATION_HOST_H
#include <vive_filter_negotiation.h>
#include "libavutil/avassert.h"

#define NEG_WORD(p) ((uint64_t)(uintptr_t)(p))
#define NEG_PTR(type, n) ((type *)(uintptr_t)(n))
#define NUM(n) NEG_PTR(AVFilterFormats, n)
#define LAYOUTS(n) NEG_PTR(AVFilterChannelLayouts, n)
#define ITEM(n) NEG_PTR(AVChannelLayout, n)

bool ff_vive_neg_shape(uint64_t layout, uint64_t list, uint64_t *count, uint64_t *refs,
                       uint64_t *all, uint64_t *counts)
{
    if (layout) {
        AVFilterChannelLayouts *f = LAYOUTS(list);
        *count = f->nb_channel_layouts;
        *refs = f->refcount;
        *all = f->all_layouts;
        *counts = f->all_counts;
    } else {
        AVFilterFormats *f = NUM(list);
        *count = f->nb_formats;
        *refs = f->refcount;
        *all = *counts = 0;
    }
    return true;
}

bool ff_vive_neg_number(uint64_t list, uint64_t at, uint64_t *value)
{
    *value = (uint32_t) NUM(list)->formats[at];
    return true;
}

bool ff_vive_neg_put_number(uint64_t list, uint64_t at, uint64_t value)
{
    NUM(list)->formats[at] = (int32_t) value;
    return true;
}

bool ff_vive_neg_set_count(uint64_t layout, uint64_t list, uint64_t count)
{
    if (layout) LAYOUTS(list)->nb_channel_layouts = count;
    else NUM(list)->nb_formats = count;
    return true;
}

bool ff_vive_neg_pixel(uint64_t fmt, uint64_t *alpha, uint64_t *chroma)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fmt);
    *alpha = !!(d->flags & AV_PIX_FMT_FLAG_ALPHA);
    *chroma = d->nb_components > 1;
    return true;
}

bool ff_vive_neg_grow_refs(uint64_t layout, uint64_t keep, uint64_t count, uint64_t *ok)
{
    void *p;
    if (layout) {
        AVFilterChannelLayouts *f = LAYOUTS(keep);
        p = av_realloc_array(f->refs, count, sizeof(*f->refs));
        if (p) f->refs = p;
    } else {
        AVFilterFormats *f = NUM(keep);
        p = av_realloc_array(f->refs, count, sizeof(*f->refs));
        if (p) f->refs = p;
    }
    *ok = !!p;
    return true;
}

bool ff_vive_neg_retarget(uint64_t layout, uint64_t keep, uint64_t pos, uint64_t drop, uint64_t index)
{
    if (layout) {
        AVFilterChannelLayouts **ref = LAYOUTS(drop)->refs[index];
        LAYOUTS(keep)->refs[pos] = ref;
        *ref = LAYOUTS(keep);
    } else {
        AVFilterFormats **ref = NUM(drop)->refs[index];
        NUM(keep)->refs[pos] = ref;
        *ref = NUM(keep);
    }
    return true;
}

bool ff_vive_neg_set_refs(uint64_t layout, uint64_t keep, uint64_t count)
{
    if (layout) LAYOUTS(keep)->refcount = count;
    else NUM(keep)->refcount = count;
    return true;
}

bool ff_vive_neg_release(uint64_t layout, uint64_t list)
{
    if (layout) {
        av_free(LAYOUTS(list)->refs);
        av_free(LAYOUTS(list)->channel_layouts);
    } else {
        av_free(NUM(list)->refs);
        av_free(NUM(list)->formats);
    }
    av_free(NEG_PTR(void, list));
    return true;
}

bool ff_vive_neg_layout_items(uint64_t list, uint64_t *data)
{
    *data = NEG_WORD(LAYOUTS(list)->channel_layouts);
    return true;
}
bool ff_vive_neg_layout_at(uint64_t items, uint64_t index, uint64_t *value)
{
    *value = NEG_WORD(ITEM(items) + index);
    return true;
}
bool ff_vive_neg_layout_props(uint64_t value, uint64_t *known, uint64_t *channels, uint64_t *valid)
{
    const AVChannelLayout *v = ITEM(value);
    *known = KNOWN(v);
    *channels = v->nb_channels;
    *valid = av_channel_layout_check(v);
    return true;
}
bool ff_vive_neg_layout_equal(uint64_t a, uint64_t b, uint64_t *equal)
{
    *equal = av_channel_layout_compare(ITEM(a), ITEM(b)) == 0;
    return true;
}
bool ff_vive_neg_new_layouts(uint64_t count, uint64_t *data)
{
    *data = NEG_WORD(av_calloc(count, sizeof(AVChannelLayout)));
    return true;
}
bool ff_vive_neg_copy_layout(uint64_t dest, uint64_t src, uint64_t *rc)
{
    *rc = (int64_t) av_channel_layout_copy(ITEM(dest), ITEM(src));
    return true;
}
bool ff_vive_neg_clear_layout(uint64_t value)
{
    av_channel_layout_uninit(ITEM(value));
    return true;
}
bool ff_vive_neg_free_items(uint64_t values)
{
    av_free(ITEM(values));
    return true;
}
bool ff_vive_neg_set_items(uint64_t list, uint64_t values, uint64_t count)
{
    AVFilterChannelLayouts *f = LAYOUTS(list);
    av_free(f->channel_layouts);
    f->channel_layouts = ITEM(values);
    f->nb_channel_layouts = count;
    return true;
}

static int ff_vive_neg_numbers(AVFilterFormats *a, AVFilterFormats *b, int check, int video, int wildcard)
{
    uint64_t result;
    av_assert0(vive_neg_merge_numbers(NEG_WORD(a), NEG_WORD(b), check, video, wildcard, AVERROR(ENOMEM), &result));
    return (int) result;
}

static int ff_vive_neg_channels(AVFilterChannelLayouts *a, AVFilterChannelLayouts *b, int check)
{
    uint64_t result;
    av_assert0(vive_neg_merge_layouts(NEG_WORD(a), NEG_WORD(b), check, AVERROR(ENOMEM), &result));
    return (int) result;
}

static int ff_vive_neg_validate(void *log, const char *name, const AVFilterFormats *f,
                                int empty_ok, int forbid_reserved)
{
    uint64_t code;
    av_assert0(vive_neg_check_numbers(NEG_WORD(f), empty_ok, AVCOL_SPC_RESERVED, forbid_reserved, &code));
    if (!code) return 0;
    if (code == 1) av_log(log, AV_LOG_ERROR, "Empty %s list\n", name);
    if (code == 2) av_log(log, AV_LOG_ERROR, "Duplicated %s\n", name);
    if (code == 3) av_log(log, AV_LOG_ERROR, "Invalid color space\n");
    return AVERROR(EINVAL);
}

static int ff_vive_neg_validate_layouts(void *log, const AVFilterChannelLayouts *f)
{
    static const char * const messages[] = {
        "", "Empty channel layout list", "Duplicated or redundant channel layout", "Inconsistent generic list"
    };
    uint64_t code;
    av_assert0(vive_neg_check_layouts(NEG_WORD(f), &code));
    if (!code) return 0;
    av_log(log, AV_LOG_ERROR, "%s\n", messages[code]);
    return AVERROR(EINVAL);
}

enum FFNegPrintMode {
    FF_NEG_PIXELS, FF_NEG_SAMPLES, FF_NEG_SPACE, FF_NEG_RANGE, FF_NEG_ALPHA,
    FF_NEG_LAYOUTS, FF_NEG_RATE
};
bool ff_vive_neg_space(uint64_t sink)
{
    av_bprint_chars(NEG_PTR(AVBPrint, sink), ' ', 1);
    return true;
}
bool ff_vive_neg_print_item(uint64_t sink, uint64_t list, uint64_t mode, uint64_t at)
{
    AVBPrint *bp = NEG_PTR(AVBPrint, sink);
    if (mode == FF_NEG_LAYOUTS) {
        av_channel_layout_describe_bprint(&LAYOUTS(list)->channel_layouts[at], bp);
    } else {
        int n = NUM(list)->formats[at];
        const char *s = NULL;
        switch (mode) {
        case FF_NEG_PIXELS:  s = av_get_pix_fmt_name(n); break;
        case FF_NEG_SAMPLES: s = av_get_sample_fmt_name(n); break;
        case FF_NEG_SPACE:   s = av_color_space_name(n); break;
        case FF_NEG_RANGE:   s = av_color_range_name(n); break;
        case FF_NEG_ALPHA:   s = av_alpha_mode_name(n); break;
        case FF_NEG_RATE:    av_bprintf(bp, "%d", n); return true;
        }
        av_bprint_append_data(bp, s, s ? strlen(s) : 0);
    }
    return true;
}
static void ff_vive_neg_print(AVBPrint *bp, const void *list, enum FFNegPrintMode mode)
{
    av_assert0(vive_neg_print(NEG_WORD(bp), NEG_WORD(list), mode, mode == FF_NEG_LAYOUTS));
}
#endif
