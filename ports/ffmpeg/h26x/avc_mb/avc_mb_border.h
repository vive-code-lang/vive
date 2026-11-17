/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_avc_mb.h>

typedef struct AvcBorder {
    const H264Context *h;
    H264SliceContext *sl;
    uint8_t *plane[3];
    int stride[3];
    int shift;
} AvcBorder;

bool vv_amb_slice(uint64_t job, uint64_t index, uint64_t *number)
{
    AvcBorder *j = (AvcBorder *)(uintptr_t)job;
    *number = j->h->slice_table[(int64_t)index];
    return true;
}

bool vv_amb_exchange(uint64_t job, uint64_t plane, uint64_t bank, uint64_t column,
                     uint64_t saved, uint64_t pixel, uint64_t swap)
{
    AvcBorder *j = (AvcBorder *)(uintptr_t)job;
    int bytes = 1 << j->shift;
    uint8_t *border = j->sl->top_borders[bank][j->sl->mb_x + (int)column] + saved * bytes;
    uint8_t *row = j->plane[plane] - j->stride[plane] + (int64_t)pixel * bytes;
    return vive_avc_mb_exchange(row, 8 * bytes, border, 8 * bytes, swap);
}

static av_always_inline void xchg_mb_border(const H264Context *h, H264SliceContext *sl,
                                            uint8_t *y, uint8_t *cb, uint8_t *cr, int stride,
                                            int uvstride, int exchange, int chroma444, int simple, int shift)
{
    AvcBorder j = {h, sl, {y, cb, cr}, {stride, uvstride, uvstride}, shift};
    vive_avc_mb_border((uintptr_t)&j, simple, FRAME_MBAFF(h), MB_MBAFF(sl), MB_FIELD(sl),
                       sl->mb_x, sl->mb_y, sl->mb_xy, h->mb_stride, h->mb_width,
                       sl->deblocking_filter, sl->slice_num, sl->top_type, exchange, chroma444,
                       CONFIG_GRAY && (h->flags & AV_CODEC_FLAG_GRAY));
}
