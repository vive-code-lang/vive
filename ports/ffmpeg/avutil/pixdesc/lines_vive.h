/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "overlap_view.h"
#include "vive_lines.h"

void av_read_image_line2(void *dst, const uint8_t *data[4], const int linesize[4],
                         const AVPixFmtDescriptor *desc, int x, int y, int c, int w,
                         int read_pal_component, int dst_element_size)
{
    const AVComponentDescriptor *comp = &desc->comp[c];
    uint8_t plan[40];
    uint64_t offset, span;
    int element = dst_element_size == 4 ? 4 : 2;
    size_t bytes = (size_t)w * element;
    FFViveOverlapView palette = { 0 };
    if (!comp->depth || !w) return;
    av_assert0(vive_pd_line_plan(plan, sizeof(plan), desc->flags, comp->step, comp->offset,
                                 comp->shift, comp->depth, x, y, linesize[comp->plane], w,
                                 &offset, &span));
    FFViveOverlapView image = ff_vive_overlap_view(data[comp->plane] + (ptrdiff_t)offset,
                                                   span, dst, bytes);
    if (read_pal_component)
        palette = ff_vive_overlap_view(data[1], AVPALETTE_SIZE, dst, bytes);
    av_assert0(vive_pd_line_read(plan, sizeof(plan), image.prefix, image.before, image.suffix,
                                 image.after, palette.prefix, palette.before, palette.suffix,
                                 palette.after, dst, bytes, image.middle, image.shared,
                                 palette.middle, palette.shared, c, element, HAVE_BIGENDIAN));
}

void av_read_image_line(uint16_t *dst, const uint8_t *data[4], const int linesize[4],
                        const AVPixFmtDescriptor *desc, int x, int y, int c, int w,
                        int read_pal_component)
{
    av_read_image_line2(dst, data, linesize, desc, x, y, c, w, read_pal_component, 2);
}

void av_write_image_line2(const void *src, uint8_t *data[4], const int linesize[4],
                          const AVPixFmtDescriptor *desc, int x, int y, int c, int w,
                          int src_element_size)
{
    const AVComponentDescriptor *comp = &desc->comp[c];
    uint8_t plan[40];
    uint64_t offset, span;
    int element = src_element_size == 4 ? 4 : 2;
    if (!comp->depth || !w) return;
    av_assert0(vive_pd_line_plan(plan, sizeof(plan), desc->flags, comp->step, comp->offset,
                                 comp->shift, comp->depth, x, y, linesize[comp->plane], w,
                                 &offset, &span));
    uint8_t *bank = data[comp->plane] + (ptrdiff_t)offset;
    FFViveOverlapView samples = ff_vive_overlap_view(src, (size_t)w * element, bank, span);
    av_assert0(vive_pd_line_write(plan, sizeof(plan), samples.prefix, samples.before,
                                  samples.suffix, samples.after, bank, span,
                                  samples.middle, samples.shared, element, HAVE_BIGENDIAN));
}

void av_write_image_line(const uint16_t *src, uint8_t *data[4], const int linesize[4],
                         const AVPixFmtDescriptor *desc, int x, int y, int c, int w)
{
    av_write_image_line2(src, data, linesize, desc, x, y, c, w, 2);
}
