/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "imgutils_transfer_api.h"
#include "overlap_view.h"
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#endif

static unsigned img_uc_granule(void)
{
#if ARCH_X86 && HAVE_X86ASM
    if (EXTERNAL_SSE4(av_get_cpu_flags()))
        return 64;
#endif
    return 1;
}

static void img_transfer_plane(uint8_t *dst, ptrdiff_t dp, const uint8_t *src, ptrdiff_t sp,
                               ptrdiff_t nominal, int height, unsigned granule)
{
    uint64_t width, first, extent, start, size;
    if (!dst || !src) return;
    av_assert0(vive_img_stream_width(nominal, sp, dp, granule, &width));
    av_assert0(vive_img_extent(sp, width, height, &first, &extent));
    av_assert0(vive_img_extent(dp, width, height, &start, &size));
    if (!extent) return;
    uint8_t *base = dst - start;
    FFViveOverlapView view = ff_vive_overlap_view(src - first, extent, base, size);
    av_assert0(vive_img_rows(view.prefix, view.before, view.suffix, view.after, base, size,
                             view.middle, view.shared, first, sp, start, dp, width, height));
}

void av_image_copy_plane(uint8_t *dst, int dp, const uint8_t *src, int sp, int width, int height)
{
    img_transfer_plane(dst, dp, src, sp, width, height, 1);
}
void av_image_copy_plane_uc_from(uint8_t *dst, ptrdiff_t dp, const uint8_t *src,
                                 ptrdiff_t sp, ptrdiff_t width, int height)
{
    img_transfer_plane(dst, dp, src, sp, width, height, img_uc_granule());
}

typedef struct FFViveImageTransfer {
    enum AVPixelFormat format;
    const uint8_t *const *src;
    uint8_t *const *dst;
    const ptrdiff_t *src_pitch, *dst_pitch;
    const int *packed_pitch;
    bool streaming;
    uint8_t *flat;
    int lines[4];
} FFViveImageTransfer;

bool ff_vive_img_linesize(uint64_t raw, uint64_t width, uint64_t plane, uint64_t *size)
{
    FFViveImageTransfer *job = (void *)(uintptr_t)raw;
    *size = (int64_t)av_image_get_linesize(job->format, width, plane);
    return true;
}
bool ff_vive_img_copy_plane(uint64_t raw, uint64_t plane, uint64_t bytes, uint64_t rows)
{
    FFViveImageTransfer *job = (void *)(uintptr_t)raw;
    img_transfer_plane(job->dst[plane], job->dst_pitch[plane],
                       job->src[plane], job->src_pitch[plane],
                       bytes, rows, job->streaming ? img_uc_granule() : 1);
    return true;
}
bool ff_vive_img_copy_palette(uint64_t raw)
{
    FFViveImageTransfer *job = (void *)(uintptr_t)raw;
    img_transfer_plane(job->dst[1], 1024, job->src[1], 1024, 1024, 1, 1);
    return true;
}
bool ff_vive_img_log_linesize(void)
{
    av_log(NULL, AV_LOG_ERROR, "av_image_get_linesize failed\n");
    return true;
}
static void img_copy_common(FFViveImageTransfer *job, int width, int height)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(job->format);
    if (desc)
        av_assert0(vive_img_copy_image(VIVE_IMAGE_COMPONENTS(desc), offsetof(AVComponentDescriptor, plane),
                                       desc->nb_components, desc->flags, desc->log2_chroma_h,
                                       (uintptr_t)job, width, height));
}

void av_image_copy(uint8_t *const dst[4], const int dp[4], const uint8_t *const src[4],
                   const int sp[4], enum AVPixelFormat fmt, int width, int height)
{
    const ptrdiff_t input[] = {sp[0], sp[1], sp[2], sp[3]};
    const ptrdiff_t output[] = {dp[0], dp[1], dp[2], dp[3]};
    FFViveImageTransfer job = { .format=fmt, .src=src, .dst=dst, .src_pitch=input, .dst_pitch=output };
    img_copy_common(&job, width, height);
}
void av_image_copy_uc_from(uint8_t *const dst[4], const ptrdiff_t dp[4],
                           const uint8_t *const src[4], const ptrdiff_t sp[4],
                           enum AVPixelFormat fmt, int width, int height)
{
    FFViveImageTransfer job = { .format=fmt, .src=src, .dst=dst, .src_pitch=sp, .dst_pitch=dp,
                                .streaming=true };
    img_copy_common(&job, width, height);
}
bool ff_vive_img_prepare_lines(uint64_t raw, uint64_t width)
{
    FFViveImageTransfer *job = (void *)(uintptr_t)raw;
    return av_image_fill_linesizes(job->lines, job->format, width) >= 0;
}
bool ff_vive_img_packed_line(uint64_t raw, uint64_t plane, uint64_t *width)
{
    FFViveImageTransfer *job = (void *)(uintptr_t)raw;
    *width = job->lines[plane];
    return true;
}
bool ff_vive_img_pack_plane(uint64_t raw, uint64_t plane, uint64_t start, uint64_t pitch,
                            uint64_t width, uint64_t rows)
{
    FFViveImageTransfer *job = (void *)(uintptr_t)raw;
    if (!rows || !width) return true;
    uint8_t *dst = job->flat + start;
    const int *stride = job->packed_pitch + plane;
    size_t extent = (rows - 1) * pitch + width;
    FFViveOverlapView storage = ff_vive_overlap_view((const uint8_t *)stride, sizeof(*stride), dst, extent);
    if (storage.shared)
        return vive_img_pack_live(raw, plane, (uintptr_t)job->src[plane], start, pitch, width, rows);
    img_transfer_plane(dst, pitch, job->src[plane], *stride,
                       width, rows, 1);
    return true;
}
bool ff_vive_img_live_row(uint64_t raw, uint64_t plane, uint64_t address, uint64_t start,
                          uint64_t width, uint64_t *next)
{
    FFViveImageTransfer *job = (void *)(uintptr_t)raw;
    const uint8_t *src = (const uint8_t *)(uintptr_t)address;
    uint8_t *dst = job->flat + start;
    FFViveOverlapView v = ff_vive_overlap_view(src, width, dst, width);
    if (!vive_img_rows(v.prefix, v.before, v.suffix, v.after, dst, width,
                       v.middle, v.shared, 0, width, 0, width, width, 1))
        return false;
    *next = (uintptr_t)(src + job->packed_pitch[plane]);
    return true;
}
bool ff_vive_img_palette_at(uint64_t raw, uint64_t start)
{
    FFViveImageTransfer *job = (void *)(uintptr_t)raw;
    uint8_t *dst = job->flat + start;
    FFViveOverlapView view = ff_vive_overlap_view(job->src[1], 1024, dst, 1024);
    return vive_img_pack_palette(view.prefix, view.before, view.suffix, view.after, dst, 1024,
                                 view.middle, view.shared, HAVE_BIGENDIAN);
}
int av_image_copy_to_buffer(uint8_t *dst, int capacity, const uint8_t *const src[4],
                            const int sp[4], enum AVPixelFormat fmt, int width, int height, int align)
{
    int size = av_image_get_buffer_size(fmt, width, height, align);
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    FFViveImageTransfer job = { .format=fmt, .src=src, .packed_pitch=sp, .flat=dst };
    if (!desc || !vive_img_pack_image(VIVE_IMAGE_COMPONENTS(desc), offsetof(AVComponentDescriptor, plane),
                                     desc->nb_components, desc->flags, desc->log2_chroma_h,
                                     (uintptr_t)&job, width, height, align, capacity, size))
        return AVERROR(EINVAL);
    return size;
}
