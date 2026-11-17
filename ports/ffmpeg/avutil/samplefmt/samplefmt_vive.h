/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_samplefmt.h>

/* Stable C storage for the pointers returned by av_get_sample_fmt_name. */
#include <sample_names.h>

const char *av_get_sample_fmt_name(enum AVSampleFormat fmt)
{
    uint64_t at;
    return vive_sample_name_offset(fmt, &at) ? (const char *)sample_names + at : NULL;
}

enum AVSampleFormat av_get_sample_fmt(const char *name)
{
    uint64_t fmt;
    size_t n = 0;
    while (n < 5 && name[n]) n++;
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
    uint64_t written;
    if (buf_size < 0) {
        /* The public ABI forwards a signed size to libc. Preserve the host's
         * oversized snprintf behavior, including bytes it elects to leave alone. */
        char text[13];
        if (vive_sample_format_text(sample_names, sizeof(sample_names), (uint8_t *)text, sizeof(text), fmt, &written) && written)
            snprintf(buf, (size_t)buf_size, "%s", text);
    } else {
        vive_sample_format_text(sample_names, sizeof(sample_names), (uint8_t *)buf, buf_size, fmt, &written);
    }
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
    uint64_t line, total, planes;
    if (!vive_sample_layout(channels, samples, fmt, align, &line, &total, &planes)) return AVERROR(EINVAL);
    if (linesize) *linesize = line;
    if (!vive_sample_fill((uintptr_t)data, (uintptr_t)buf, planes, line))
        return AVERROR(EINVAL);
    return total;
}

bool ff_vive_sample_malloc(uint64_t bytes, uint64_t *ptr)
{
    *ptr = (uintptr_t)av_malloc(bytes);
    return *ptr != 0;
}
bool ff_vive_sample_calloc(uint64_t output, uint64_t planes, uint64_t *ptr)
{
    uint8_t **table = av_calloc(planes, sizeof(*table));
    *(uint8_t ***)(uintptr_t)output = table;
    *ptr = (uintptr_t)table;
    return table != NULL;
}
bool ff_vive_sample_clear(uint64_t output)
{
    *(uint8_t ***)(uintptr_t)output = NULL;
    return true;
}
bool ff_vive_sample_free(uint64_t ptr)
{
    av_free((void *)(uintptr_t)ptr);
    return true;
}
bool ff_vive_sample_set_pointer(uint64_t slots, uint64_t i, uint64_t base, uint64_t offset)
{
    uint8_t *p = (uint8_t *)(uintptr_t)base;
    ((uint8_t **)(uintptr_t)slots)[i] = p ? p + offset : NULL;
    return true;
}
bool ff_vive_sample_set_line(uint64_t lineout, uint64_t line)
{
    if (lineout) *(int *)(uintptr_t)lineout = line;
    return true;
}

int av_samples_alloc(uint8_t **data, int *linesize, int channels, int samples, enum AVSampleFormat fmt, int align)
{
    uint64_t result, nomem = 0;
    return vive_sample_alloc((uintptr_t)data, (uintptr_t)linesize, channels, samples, fmt, align, &result, &nomem) && result
           ? (int)result : AVERROR(nomem ? ENOMEM : EINVAL);
}
int av_samples_alloc_array_and_samples(uint8_t ***data, int *linesize, int channels, int samples,
                                       enum AVSampleFormat fmt, int align)
{
    uint64_t result, nomem = 0;
    return vive_sample_alloc_array((uintptr_t)data, (uintptr_t)linesize, channels, samples, fmt, align, &result, &nomem) && result
           ? (int)result : AVERROR(nomem ? ENOMEM : EINVAL);
}

/* C supplies valid native plane arrays and pointer ranges. Each actual
 * overlap enters Vive as one mutable view to avoid creating conflicting loans. */
bool ff_vive_sample_copy_plane(uint64_t dst, uint64_t src, uint64_t index,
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
bool ff_vive_sample_fill_plane(uint64_t dst, uint64_t index, uint64_t at, uint64_t bytes, uint64_t silence)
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
