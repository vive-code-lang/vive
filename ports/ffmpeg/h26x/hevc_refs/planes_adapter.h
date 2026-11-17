/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_refs.h>

bool ff_vive_hplanes_alpha_layout(uint64_t alpha, uint64_t base, uint64_t *source,
                                 uint64_t *data, uint64_t *count, uint64_t *bug)
{
    AVFrame *a = (AVFrame *)(uintptr_t)alpha;
    *source = (uintptr_t)av_frame_get_plane_buffer((AVFrame *)(uintptr_t)base, 3);
    *data = (uintptr_t)a->data[0];
    *count = FF_ARRAY_ELEMS(a->buf);
    *bug = (uint32_t)AVERROR_BUG;
    return true;
}

bool ff_vive_hplanes_buffer(uint64_t alpha, uint64_t i, uint64_t *present,
                            uint64_t *start, uint64_t *size)
{
    const AVBufferRef *buf = ((AVFrame *)(uintptr_t)alpha)->buf[i];
    *present = buf != NULL;
    *start = buf ? (uintptr_t)buf->data : 0;
    *size = buf ? buf->size : 0;
    return true;
}

bool ff_vive_hplanes_replace(uint64_t alpha, uint64_t i, uint64_t source, uint64_t *status)
{
    AVFrame *a = (AVFrame *)(uintptr_t)alpha;
    *status = (uint32_t)av_buffer_replace(&a->buf[i], (AVBufferRef *)(uintptr_t)source);
    return true;
}

bool ff_vive_hplanes_bind(uint64_t alpha, uint64_t base)
{
    AVFrame *a = (AVFrame *)(uintptr_t)alpha;
    const AVFrame *b = (const AVFrame *)(uintptr_t)base;
    a->linesize[0] = b->linesize[3];
    a->data[0] = b->data[3];
    return true;
}

bool ff_vive_hplanes_shape(uint64_t ref, uint64_t *width, uint64_t *height, uint64_t *bits,
                           uint64_t *wide, uint64_t *big)
{
    const HEVCSPS *sps = (const HEVCSPS *)(uintptr_t)ref;
    *width = sps->width;
    *height = sps->height;
    *bits = sps->bit_depth;
    *wide = sps->pixel_shift;
    *big = HAVE_BIGENDIAN;
    return true;
}

bool ff_vive_hplanes_plane(uint64_t ref, uint64_t i, uint64_t *data, uint64_t *pitch)
{
    const AVFrame *f = ((HEVCFrame *)(uintptr_t)ref)->f;
    *data = (uintptr_t)f->data[i];
    *pitch = (int64_t)f->linesize[i];
    return true;
}

bool ff_vive_hplanes_subsampling(uint64_t ref, uint64_t i, uint64_t *horizontal, uint64_t *vertical)
{
    const HEVCSPS *sps = (const HEVCSPS *)(uintptr_t)ref;
    *horizontal = sps->hshift[i];
    *vertical = sps->vshift[i];
    return true;
}

bool ff_vive_hplanes_fill(uint64_t low, uint64_t size, uint64_t columns, uint64_t rows,
                          uint64_t stride, uint64_t first, uint64_t negative, uint64_t bits,
                          uint64_t wide, uint64_t big)
{
    return vive_hevc_ref_neutral((uint8_t *)(uintptr_t)low, size, columns, rows,
                                 stride, first, negative, bits, wide, big);
}
