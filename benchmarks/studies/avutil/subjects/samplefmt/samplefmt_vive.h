/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_samplefmt.h>

/* Stable C storage for the pointers returned by av_get_sample_fmt_name. */
static const uint8_t sample_names[AV_SAMPLE_FMT_NB][5] = {
    "u8", "s16", "s32", "flt", "dbl", "u8p", "s16p", "s32p", "fltp", "dblp", "s64", "s64p",
};

const char *av_get_sample_fmt_name(enum AVSampleFormat fmt)
{
    uint64_t at;
    return vive_sample_name_offset(fmt, &at) ? (const char *)sample_names + at : NULL;
}

enum AVSampleFormat av_get_sample_fmt(const char *name)
{
    uint64_t fmt;
    size_t n = 0;
    while (n < sizeof(sample_names[0]) && name[n]) n++;
    return vive_sample_find((const uint8_t *)&sample_names, sizeof(sample_names), (const uint8_t *)name, n, &fmt)
           ? (enum AVSampleFormat)fmt : AV_SAMPLE_FMT_NONE;
}

enum AVSampleFormat av_get_alt_sample_fmt(enum AVSampleFormat fmt, int planar)
{
    uint64_t result;
    return vive_sample_alt(fmt, planar, &result) ? (enum AVSampleFormat)result : AV_SAMPLE_FMT_NONE;
}
enum AVSampleFormat av_get_packed_sample_fmt(enum AVSampleFormat fmt) { return av_get_alt_sample_fmt(fmt, 0); }
enum AVSampleFormat av_get_planar_sample_fmt(enum AVSampleFormat fmt) { return av_get_alt_sample_fmt(fmt, 1); }

char *av_get_sample_fmt_string(char *buf, int buf_size, enum AVSampleFormat fmt)
{
    /* A negative int cannot describe a checked writable view. Pinned FFmpeg
     * passes it to libc as size_t, whose oversized snprintf behavior is native. */
    if (buf_size < 0) {
        if (fmt < 0) snprintf(buf, buf_size, "name   depth");
        else if (fmt < AV_SAMPLE_FMT_NB)
            snprintf(buf, buf_size, "%-6s   %2d ", av_get_sample_fmt_name(fmt), av_get_bytes_per_sample(fmt) * 8);
        return buf;
    }
    uint64_t written;
    size_t cap = FFMIN(buf_size, 13);
    vive_sample_format_text((const uint8_t *)&sample_names, sizeof(sample_names), (uint8_t *)buf, cap, fmt, &written);
    return buf;
}

int av_get_bytes_per_sample(enum AVSampleFormat fmt)
{
    uint64_t width, planar, alt;
    return vive_sample_info(fmt, &width, &planar, &alt) ? (int)width : 0;
}
int av_sample_fmt_is_planar(enum AVSampleFormat fmt)
{
    uint64_t width, planar, alt;
    return vive_sample_info(fmt, &width, &planar, &alt) ? (int)planar : 0;
}

int av_samples_get_buffer_size(int *linesize, int channels, int samples, enum AVSampleFormat fmt, int align)
{
    uint64_t line, total, planes;
    if (!vive_sample_layout(channels, samples, fmt, align, &line, &total, &planes)) return AVERROR(EINVAL);
    if (linesize) *linesize = line;
    return total;
}

int av_samples_fill_arrays(uint8_t **data, int *linesize, const uint8_t *buf, int channels,
                          int samples, enum AVSampleFormat fmt, int align)
{
    uint64_t line, total, planes, filled;
    if (!vive_sample_layout(channels, samples, fmt, align, &line, &total, &planes)) return AVERROR(EINVAL);
    if (linesize) *linesize = line;
    if (!vive_sample_fill((uint8_t *)data, planes * sizeof(*data), (uintptr_t)buf, planes, line, &filled))
        return AVERROR(EINVAL);
    return total;
}

bool vive_sample_malloc(uint64_t bytes, uint64_t *ptr)
{
    *ptr = (uintptr_t)av_malloc(bytes);
    return *ptr != 0;
}
bool vive_sample_calloc(uint64_t output, uint64_t planes, uint64_t *ptr)
{
    uint8_t **table = av_calloc(planes, sizeof(*table));
    *(uint8_t ***)(uintptr_t)output = table;
    *ptr = (uintptr_t)table;
    return table != NULL;
}
bool vive_sample_clear(uint64_t output)
{
    *(uint8_t ***)(uintptr_t)output = NULL;
    return true;
}
bool vive_sample_free(uint64_t ptr)
{
    av_free((void *)(uintptr_t)ptr);
    return true;
}
bool vive_sample_install(uint64_t slots, uint64_t lineout, uint64_t ptr, uint64_t planes, uint64_t line,
                         uint64_t active, uint64_t silence)
{
    uint64_t written;
    if (lineout) *(int *)(uintptr_t)lineout = line;
    return vive_sample_fill((uint8_t *)(uintptr_t)slots, planes * sizeof(uint8_t *), ptr, planes, line, &written) &&
           vive_sample_initialize((uint8_t *)(uintptr_t)ptr, planes * line, planes, line, active, silence, &written);
}

int av_samples_alloc(uint8_t **data, int *linesize, int channels, int samples, enum AVSampleFormat fmt, int align)
{
    uint64_t result;
    return vive_sample_alloc((uintptr_t)data, (uintptr_t)linesize, channels, samples, fmt, align, &result)
           ? (int)result : AVERROR(EINVAL);
}
int av_samples_alloc_array_and_samples(uint8_t ***data, int *linesize, int channels, int samples,
                                       enum AVSampleFormat fmt, int align)
{
    uint64_t result;
    return vive_sample_alloc_array((uintptr_t)data, (uintptr_t)linesize, channels, samples, fmt, align, &result)
           ? (int)result : AVERROR(EINVAL);
}

/* C supplies valid native plane arrays and pointer ranges. Each actual
 * overlap enters Vive as one mutable view to avoid creating conflicting loans. */
bool vive_sample_copy_plane(uint64_t dst, uint64_t src, uint64_t index,
                            uint64_t to, uint64_t from, uint64_t bytes)
{
    uint64_t written;
    if (!bytes) return true;
    uint8_t *d = ((uint8_t *const *)(uintptr_t)dst)[index] + (int64_t)to;
    uint8_t *s = ((uint8_t *const *)(uintptr_t)src)[index] + (int64_t)from;
    uintptr_t a = (uintptr_t)d, b = (uintptr_t)s, gap = a > b ? a - b : b - a;
    if (gap >= bytes) return vive_sample_disjoint(s, bytes, d, bytes, &written);
    return a <= b ? vive_sample_within(d, bytes + gap, gap, 0, bytes, &written)
                  : vive_sample_within(s, bytes + gap, 0, gap, bytes, &written);
}
bool vive_sample_fill_plane(uint64_t dst, uint64_t index, uint64_t at, uint64_t bytes, uint64_t silence)
{
    uint64_t written;
    if (!bytes) return true;
    uint8_t *d = ((uint8_t *const *)(uintptr_t)dst)[index] + (int64_t)at;
    return vive_sample_paint(d, bytes, silence, &written);
}

int av_samples_copy(uint8_t *const *dst, uint8_t *const *src, int dst_offset, int src_offset,
                    int samples, int channels, enum AVSampleFormat fmt)
{
    uint64_t moved;
    return vive_sample_copy((uintptr_t)dst, (uintptr_t)src, dst_offset, src_offset, samples, channels, fmt, &moved)
           ? 0 : AVERROR(EINVAL);
}
int av_samples_set_silence(uint8_t *const *data, int offset, int samples, int channels, enum AVSampleFormat fmt)
{
    uint64_t moved;
    return vive_sample_silence((uintptr_t)data, offset, samples, channels, fmt, &moved) ? 0 : AVERROR(EINVAL);
}
