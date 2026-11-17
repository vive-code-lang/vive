/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IMGUTILS_LAYOUT_H
#define VIVE_IMGUTILS_LAYOUT_H
#include "imgutils_layout_api.h"
#include "overlap_view.h"

/* Borrow the four actual AVComponentDescriptor records, including unused
 * slots. Offsets for secondary fields come from the FFmpeg public ABI. */
#define VIVE_IMAGE_COMPONENTS(d) ((d) ? (const uint8_t *)(d)->comp : NULL), \
    ((d) ? sizeof((d)->comp) : 0), sizeof(AVComponentDescriptor), HAVE_BIGENDIAN
#define VIVE_IMAGE_STEPS(d) VIVE_IMAGE_COMPONENTS(d), offsetof(AVComponentDescriptor, step)
#define VIVE_IMAGE_ROWS(d) VIVE_IMAGE_STEPS(d), ((d) ? (d)->flags : 0), ((d) ? (d)->log2_chroma_w : 0)
#define VIVE_IMAGE_LAYOUT_VIEW(d) VIVE_IMAGE_ROWS(d), ((d) ? (d)->log2_chroma_h : 0)
#define VIVE_IMAGE_HEIGHTS(d) VIVE_IMAGE_COMPONENTS(d), ((d) ? (d)->flags : 0), ((d) ? (d)->log2_chroma_h : 0)
#define VIVE_IMAGE_OUTPUTS(x) &(x)[0], &(x)[1], &(x)[2], &(x)[3]
#define VIVE_IMAGE_STRIDES(x) (uint64_t)(int64_t)(x)[0], (uint64_t)(int64_t)(x)[1], \
    (uint64_t)(int64_t)(x)[2], (uint64_t)(int64_t)(x)[3]

void av_image_fill_max_pixsteps(int steps[4], int comps[4], const AVPixFmtDescriptor *d)
{
    size_t step_bytes = 4 * sizeof(*steps), index_bytes = comps ? 4 * sizeof(*comps) : 0;
    FFViveOverlapView v = ff_vive_overlap_view((const uint8_t *)steps, step_bytes, (uint8_t *)comps, index_bytes);
    /* Both arrays came from writable arguments. The three grants are disjoint. */
    av_assert0(vive_image_steps(VIVE_IMAGE_STEPS(d), (uint8_t *)v.prefix, v.before,
                                (uint8_t *)v.suffix, v.after, (uint8_t *)comps, index_bytes, v.middle, v.shared));
}

int av_image_get_linesize(enum AVPixelFormat format, int width, int plane)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(format);
    uint64_t result;
    av_assert0(vive_image_linesize(VIVE_IMAGE_ROWS(d),
                                   (uint32_t)width, (uint32_t)plane, AVERROR(EINVAL), &result));
    return (int)result;
}
int av_image_fill_linesizes(int lines[4], enum AVPixelFormat format, int width)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(format);
    uint64_t out[4], rc;
    av_assert0(vive_image_linesizes(VIVE_IMAGE_ROWS(d),
                                    (uint32_t)width, AVERROR(EINVAL), VIVE_IMAGE_OUTPUTS(out), &rc));
    for (int i = 0; i < 4; i++) lines[i] = (int)out[i];
    return (int)rc;
}
int av_image_fill_plane_sizes(size_t sizes[4], enum AVPixelFormat format, int height, const ptrdiff_t lines[4])
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(format);
    uint8_t *dst = (uint8_t *)sizes;
    size_t bytes = 4 * sizeof(*sizes);
    FFViveOverlapView v = ff_vive_overlap_view((const uint8_t *)lines, 4 * sizeof(*lines), dst, bytes);
    uint64_t rc;
    av_assert0(vive_image_sizes(VIVE_IMAGE_HEIGHTS(d), (int64_t)height, SIZE_MAX, v.prefix, v.before, v.suffix,
                                v.after, dst, bytes, v.middle, v.shared, sizeof(*lines), sizeof(*sizes), AVERROR(EINVAL), &rc));
    return (int)rc;
}
int av_image_fill_pointers(uint8_t *data[4], enum AVPixelFormat format, int height,
                           uint8_t *buf, const int lines[4])
{
    ptrdiff_t strides[4];
    size_t sizes[4];
    uint64_t offset[4], result;
    memset(data, 0, 4 * sizeof(*data));
    for (int i = 0; i < 4; i++) strides[i] = lines[i];
    int rc = av_image_fill_plane_sizes(sizes, format, height, strides);
    if (rc < 0) return rc;
    av_assert0(vive_image_pointers(sizes[0], sizes[1], sizes[2], sizes[3], AVERROR(EINVAL),
                                   VIVE_IMAGE_OUTPUTS(offset), &result));
    for (int i = 0; i < 4; i++)
        data[i] = buf && offset[i] != UINT64_MAX ? buf + offset[i] : NULL;
    return (int)result;
}
int avpriv_set_systematic_pal2(uint32_t pal[256], enum AVPixelFormat format)
{
    uint64_t written;
    return vive_image_palette((uint8_t *)pal, 256 * sizeof(*pal), format, HAVE_BIGENDIAN, &written) ? 0 : AVERROR(EINVAL);
}

typedef struct FFViveImageLog {
    const AVClass *class;
    int offset;
    void *parent;
} FFViveImageLog;
static const AVClass ff_vive_image_log_class = {
    .class_name = "IMGUTILS",
    .item_name = av_default_item_name,
    .version = LIBAVUTIL_VERSION_INT,
    .log_level_offset_offset = offsetof(FFViveImageLog, offset),
    .parent_log_context_offset = offsetof(FFViveImageLog, parent),
};
int av_image_check_size2(unsigned w, unsigned h, int64_t max_pixels, enum AVPixelFormat format,
                         int log_offset, void *log_ctx)
{
    FFViveImageLog log = { &ff_vive_image_log_class, log_offset, log_ctx };
    int row = av_image_get_linesize(format, (int)w, 0);
    uint64_t reason;
    av_assert0(vive_image_check_size((int64_t)row, w, h, max_pixels, &reason));
    if (reason == 1)
        av_log(&log, AV_LOG_ERROR, "Picture size %ux%u is invalid\n", w, h);
    if (reason == 2)
        av_log(&log, AV_LOG_ERROR, "Picture size %ux%u exceeds specified max pixel count %"PRId64", see the documentation if you wish to increase it\n", w, h, max_pixels);
    return reason ? AVERROR(EINVAL) : 0;
}
int av_image_check_size(unsigned w, unsigned h, int offset, void *ctx)
{
    return av_image_check_size2(w, h, INT64_MAX, AV_PIX_FMT_NONE, offset, ctx);
}
int av_image_check_sar(unsigned w, unsigned h, AVRational sar)
{
    uint64_t accepted;
    av_assert0(vive_image_sar(w, h, (uint32_t)sar.num, (uint32_t)sar.den, &accepted));
    return accepted ? 0 : AVERROR(EINVAL);
}

typedef struct FFViveImageLayout {
    enum AVPixelFormat format;
    int width, height;
    int *lines;
    uint8_t **data;
} FFViveImageLayout;
#define VIVE_IMAGE_JOB(raw) ((FFViveImageLayout *)(uintptr_t)(raw))

bool ff_vive_image_check_dimensions(uint64_t raw, uint64_t *result)
{
    FFViveImageLayout *j = VIVE_IMAGE_JOB(raw);
    *result = (int64_t)av_image_check_size(j->width, j->height, 0, NULL);
    return true;
}
bool ff_vive_image_read_lines(uint64_t raw, uint64_t width, uint64_t *status)
{
    FFViveImageLayout *j = VIVE_IMAGE_JOB(raw);
    *status = (int64_t)av_image_fill_linesizes(j->lines, j->format, (int)width);
    return true;
}
bool ff_vive_image_align_lines(uint64_t raw, uint64_t align)
{
    int *lines = VIVE_IMAGE_JOB(raw)->lines;
    uint64_t out[4];
    av_assert0(vive_image_alignment(VIVE_IMAGE_STRIDES(lines), align, VIVE_IMAGE_OUTPUTS(out)));
    for (int i = 0; i < 4; i++) lines[i] = (int)out[i];
    return true;
}
bool ff_vive_image_measure(uint64_t raw, uint64_t *status, uint64_t *a, uint64_t *b, uint64_t *c, uint64_t *d)
{
    FFViveImageLayout *j = VIVE_IMAGE_JOB(raw);
    ptrdiff_t lines[] = { j->lines[0], j->lines[1], j->lines[2], j->lines[3] };
    size_t sizes[4];
    *status = (int64_t)av_image_fill_plane_sizes(sizes, j->format, j->height, lines);
    *a = sizes[0]; *b = sizes[1]; *c = sizes[2]; *d = sizes[3];
    return true;
}
bool ff_vive_image_assign(uint64_t raw, uint64_t address, uint64_t *status)
{
    FFViveImageLayout *j = VIVE_IMAGE_JOB(raw);
    *status = (int64_t)av_image_fill_pointers(j->data, j->format, j->height, (uint8_t *)(uintptr_t)address, j->lines);
    return true;
}
bool ff_vive_image_allocate_bytes(uint64_t size, uint64_t *address)
{
    *address = (uintptr_t)av_malloc((size_t)size);
    return *address != 0;
}
bool ff_vive_image_free_bytes(uint64_t address) { av_free((void *)(uintptr_t)address); return true; }
bool ff_vive_image_write_palette(uint64_t raw)
{
    FFViveImageLayout *j = VIVE_IMAGE_JOB(raw);
    avpriv_set_systematic_pal2((uint32_t *)j->data[1], j->format);
    return true;
}
bool ff_vive_image_warn_alignment(uint64_t raw)
{
    av_log(NULL, AV_LOG_ERROR, "Formats with a palette require a minimum alignment of 4\n");
    return true;
}
bool ff_vive_image_palette_span(uint64_t raw, uint64_t *distance, uint64_t *first_line)
{
    FFViveImageLayout *j = VIVE_IMAGE_JOB(raw);
    *distance = j->data[1] ? (int64_t)(j->data[1] - j->data[0]) : 0;
    *first_line = (uint32_t)j->lines[0];
    return true;
}
bool ff_vive_image_zero_padding(uint64_t raw, uint64_t start, uint64_t end)
{
    return vive_image_clear_gap(VIVE_IMAGE_JOB(raw)->data[0], (size_t)end, start);
}
static int ff_vive_image_prepare(FFViveImageLayout *j, unsigned mode, const uint8_t *src, int align)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(j->format);
    uint64_t result;
    av_assert0(vive_image_prepare((uintptr_t)j, mode, (uintptr_t)src, (uint32_t)j->width, (uint32_t)j->height,
                                  (uint32_t)align, d ? d->flags : 0, d != NULL, SIZE_MAX,
                                  AVERROR(EINVAL), AVERROR(ENOMEM), &result));
    return (int)result;
}
int av_image_alloc(uint8_t *data[4], int lines[4], int w, int h, enum AVPixelFormat format, int align)
{
    FFViveImageLayout j = { format, w, h, lines, data };
    return ff_vive_image_prepare(&j, 0, NULL, align);
}
int av_image_fill_arrays(uint8_t *data[4], int lines[4], const uint8_t *src,
                         enum AVPixelFormat format, int w, int h, int align)
{
    FFViveImageLayout j = { format, w, h, lines, data };
    return ff_vive_image_prepare(&j, 1, src, align);
}
int av_image_get_buffer_size(enum AVPixelFormat format, int w, int h, int align)
{
    int lines[4];
    FFViveImageLayout j = { format, w, h, lines, NULL };
    return ff_vive_image_prepare(&j, 2, NULL, align);
}
#endif
