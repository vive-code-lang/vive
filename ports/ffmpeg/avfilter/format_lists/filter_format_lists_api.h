/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_filter_format_lists.h"
#define FFL_P(T, w) ((T *)(uintptr_t)(w))
#define FFL_W(p) ((uint64_t)(uintptr_t)(p))
#define FFL_I(n) ((uint64_t)(int64_t)(n))
#define FFL_CALL(name, ...) av_assert0(vive_ffl_##name(__VA_ARGS__))

/* Preserve the two FFmpeg structure types at their field and allocator boundaries. */
#define FFL_ACCESS(kind, T, E, entries, count, allocate) \
    bool ff_ffl_new_##kind(uint64_t *out) \
    { *out = FFL_W(av_mallocz(sizeof(T))); return true; } \
    bool ff_ffl_slot_##kind(uint64_t ref, uint64_t *out) \
    { *out = FFL_W(*FFL_P(T *, ref)); return true; } \
    bool ff_ffl_point_##kind(uint64_t ref, uint64_t list) \
    { *FFL_P(T *, ref) = FFL_P(T, list); return true; } \
    bool ff_ffl_count_##kind(uint64_t list, uint64_t *out) \
    { *out = FFL_P(T, list)->count; return true; } \
    bool ff_ffl_set_count_##kind(uint64_t list, uint64_t n) \
    { FFL_P(T, list)->count = n; return true; } \
    bool ff_ffl_data_##kind(uint64_t list, uint64_t *out) \
    { *out = FFL_W(FFL_P(T, list)->entries); return true; } \
    bool ff_ffl_set_data_##kind(uint64_t list, uint64_t data) \
    { FFL_P(T, list)->entries = FFL_P(E, data); return true; } \
    bool ff_ffl_alloc_data_##kind(uint64_t n, uint64_t *out) \
    { *out = FFL_W(allocate(n, sizeof(E))); return true; } \
    bool ff_ffl_grow_data_##kind(uint64_t data, uint64_t n, uint64_t *out) \
    { *out = FFL_W(av_realloc_array(FFL_P(E, data), n, sizeof(E))); return true; } \
    bool ff_ffl_refs_##kind(uint64_t list, uint64_t *data, uint64_t *n) \
    { *data = FFL_W(FFL_P(T, list)->refs); *n = FFL_P(T, list)->refcount; return true; } \
    bool ff_ffl_grow_refs_##kind(uint64_t data, uint64_t n, uint64_t *out) \
    { *out = FFL_W(av_realloc_array(FFL_P(T **, data), n, sizeof(T **))); return true; } \
    bool ff_ffl_set_refs_##kind(uint64_t list, uint64_t data, uint64_t n) \
    { FFL_P(T, list)->refs = FFL_P(T **, data); FFL_P(T, list)->refcount = n; return true; } \
    bool ff_ffl_ref_at_##kind(uint64_t data, uint64_t i, uint64_t *out) \
    { *out = FFL_W(FFL_P(T **, data)[i]); return true; } \
    bool ff_ffl_set_ref_##kind(uint64_t data, uint64_t i, uint64_t ref) \
    { FFL_P(T **, data)[i] = FFL_P(T *, ref); return true; } \
    bool ff_ffl_shift_refs_##kind(uint64_t data, uint64_t i, uint64_t n) \
    { T ***refs = FFL_P(T **, data); memmove(refs + i, refs + i + 1, n * sizeof(*refs)); return true; }
FFL_ACCESS(formats, AVFilterFormats, int, formats, nb_formats, av_malloc_array)
FFL_ACCESS(layouts, AVFilterChannelLayouts, AVChannelLayout, channel_layouts, nb_channel_layouts, av_calloc)
#undef FFL_ACCESS

enum FFLSource { FFL_INT, FFL_SAMPLE, FFL_PIXEL };
bool ff_ffl_no_memory(uint64_t *out)
{ *out = FFL_I(AVERROR(ENOMEM)); return true; }
bool ff_ffl_free(uint64_t block)
{ av_free(FFL_P(void, block)); return true; }
bool ff_ffl_number(uint64_t src, uint64_t kind, uint64_t i, uint64_t *out)
{
    switch (kind) {
    case FFL_PIXEL:  *out = FFL_I(FFL_P(const enum AVPixelFormat, src)[i]); break;
    case FFL_SAMPLE: *out = FFL_I(FFL_P(const enum AVSampleFormat, src)[i]); break;
    default:         *out = FFL_I(FFL_P(const int, src)[i]); break;
    }
    return true;
}
bool ff_ffl_set_number(uint64_t data, uint64_t i, uint64_t value)
{ FFL_P(int, data)[i] = (int)value; return true; }
bool ff_ffl_layout_at(uint64_t data, uint64_t i, uint64_t *out)
{ *out = FFL_W(FFL_P(AVChannelLayout, data) + i); return true; }
bool ff_ffl_channels(uint64_t item, uint64_t *out)
{ *out = FFL_P(const AVChannelLayout, item)->nb_channels; return true; }
bool ff_ffl_copy_layout(uint64_t dst, uint64_t src, uint64_t *out)
{ *out = FFL_I(av_channel_layout_copy(FFL_P(AVChannelLayout, dst), FFL_P(const AVChannelLayout, src))); return true; }
bool ff_ffl_clear_layout(uint64_t at)
{ av_channel_layout_uninit(FFL_P(AVChannelLayout, at)); return true; }
bool ff_ffl_zero_layout(uint64_t at)
{ memset(FFL_P(AVChannelLayout, at), 0, sizeof(AVChannelLayout)); return true; }
bool ff_ffl_set_wildcards(uint64_t list, uint64_t layouts, uint64_t counts)
{
    AVFilterChannelLayouts *l = FFL_P(AVFilterChannelLayouts, list);
    l->all_layouts = layouts;
    l->all_counts = counts;
    return true;
}
bool ff_ffl_descriptor(uint64_t i, uint64_t *out)
{ *out = FFL_W(av_pix_fmt_desc_get(i)); return true; }
bool ff_ffl_pixel_fields(uint64_t raw, uint64_t *flags, uint64_t *w, uint64_t *h)
{
    const AVPixFmtDescriptor *d = FFL_P(const AVPixFmtDescriptor, raw);
    *flags = (unsigned)d->flags;
    *w = d->log2_chroma_w;
    *h = d->log2_chroma_h;
    return true;
}
bool ff_ffl_pixel_flags(uint64_t *hw, uint64_t *planar, uint64_t *flat)
{ *hw = AV_PIX_FMT_FLAG_HWACCEL; *planar = AV_PIX_FMT_FLAG_PLANAR; *flat = FF_PIX_FMT_FLAG_SW_FLAT_SUB; return true; }
bool ff_ffl_assert_count(uint64_t list, uint64_t n)
{ av_assert0(FFL_P(AVFilterFormats, list)->nb_formats == n); return true; }
bool ff_ffl_sample_name(uint64_t i, uint64_t *name)
{ *name = FFL_W(av_get_sample_fmt_name(i)); return true; }
bool ff_ffl_sample_bytes(uint64_t i, uint64_t *width)
{ *width = av_get_bytes_per_sample(i); return true; }
bool ff_ffl_sample_planar(uint64_t i, uint64_t *yes)
{ *yes = av_sample_fmt_is_planar(i); return true; }

int ff_pixfmt_is_in(enum AVPixelFormat fmt, const enum AVPixelFormat *fmts)
{ uint64_t yes; FFL_CALL(contains, FFL_W(fmts), FFL_I(fmt), &yes); return yes; }

#define FFL_MAKE(name, T, kind) \
    AVFilterFormats *ff_make_##name##_list(const T *fmts) \
    { uint64_t out; FFL_CALL(make_numbers, FFL_W(fmts), kind, &out); return FFL_P(AVFilterFormats, out); }
FFL_MAKE(format, int, FFL_INT)
FFL_MAKE(sample_format, enum AVSampleFormat, FFL_SAMPLE)
FFL_MAKE(pixel_format, enum AVPixelFormat, FFL_PIXEL)
#undef FFL_MAKE

AVFilterChannelLayouts *ff_make_channel_layout_list(const AVChannelLayout *fmts)
{ uint64_t out; FFL_CALL(make_layouts, FFL_W(fmts), &out); return FFL_P(AVFilterChannelLayouts, out); }
AVFilterFormats *ff_make_formats_list_singleton(int fmt)
{ return ff_make_format_list((int[]){ fmt, -1 }); }
int ff_add_format(AVFilterFormats **ref, int64_t fmt)
{ uint64_t rc; FFL_CALL(add_formats, FFL_W(ref), FFL_I(fmt), &rc); return (int)rc; }
int ff_add_channel_layout(AVFilterChannelLayouts **ref, const AVChannelLayout *layout)
{
    uint64_t rc;
    av_assert1(!(*ref && (*ref)->all_layouts));
    FFL_CALL(add_layouts, FFL_W(ref), FFL_W(layout), &rc);
    return (int)rc;
}
AVFilterFormats *ff_formats_pixdesc_filter(unsigned want, unsigned reject)
{ uint64_t out; FFL_CALL(pixels, want, reject, &out); return FFL_P(AVFilterFormats, out); }
AVFilterFormats *ff_all_formats(enum AVMediaType type)
{
    AVFilterFormats *list = NULL;
    uint64_t out;
    FFL_CALL(all_formats, FFL_W(&list), FFL_I(type), AVMEDIA_TYPE_VIDEO, AVMEDIA_TYPE_AUDIO, &out);
    return FFL_P(AVFilterFormats, out);
}
AVFilterFormats *ff_planar_sample_fmts(void)
{
    AVFilterFormats *list = NULL;
    uint64_t out;
    FFL_CALL(planar, FFL_W(&list), &out);
    return FFL_P(AVFilterFormats, out);
}
AVFilterFormats *ff_all_samplerates(void)
{ uint64_t out; FFL_CALL(empty, &out); return FFL_P(AVFilterFormats, out); }
static AVFilterChannelLayouts *ffl_all_layouts(int counts)
{ uint64_t out; FFL_CALL(all_layouts, counts, &out); return FFL_P(AVFilterChannelLayouts, out); }
AVFilterChannelLayouts *ff_all_channel_layouts(void) { return ffl_all_layouts(0); }
AVFilterChannelLayouts *ff_all_channel_counts(void) { return ffl_all_layouts(1); }
AVFilterFormats *ff_all_color_spaces(void)
{
    AVFilterFormats *list = NULL;
    uint64_t out;
    FFL_CALL(spaces, FFL_W(&list), AVCOL_SPC_NB, AVCOL_SPC_RESERVED, AVCOL_SPC_UNSPECIFIED, &out);
    return FFL_P(AVFilterFormats, out);
}
static AVFilterFormats *ffl_range(unsigned n)
{
    AVFilterFormats *list = NULL;
    uint64_t out;
    FFL_CALL(range, FFL_W(&list), n, &out);
    return FFL_P(AVFilterFormats, out);
}
AVFilterFormats *ff_all_color_ranges(void) { return ffl_range(AVCOL_RANGE_NB); }
AVFilterFormats *ff_all_alpha_modes(void) { return ffl_range(AVALPHA_MODE_NB); }

#define FFL_REFS(name, kind, T) \
    int ff_##name##_ref(T *list, T **ref) \
    { uint64_t rc; FFL_CALL(ref_##kind, FFL_W(list), FFL_W(ref), &rc); return (int)rc; } \
    void ff_##name##_unref(T **ref) \
    { FFL_CALL(unref_##kind, FFL_W(ref)); }
FFL_REFS(formats, formats, AVFilterFormats)
FFL_REFS(channel_layouts, layouts, AVFilterChannelLayouts)
#undef FFL_REFS
void ff_channel_layouts_changeref(AVFilterChannelLayouts **oldref, AVFilterChannelLayouts **newref)
{ FFL_CALL(move_layouts, FFL_W(oldref), FFL_W(newref)); }

#define FORMATS_CHANGEREF(oldref, newref) \
    av_assert0(vive_ffl_move_formats((uintptr_t)(oldref), (uintptr_t)(newref)))
#undef FFL_CALL
#undef FFL_I
#undef FFL_W
#undef FFL_P
