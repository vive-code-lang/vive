/* SPDX-License-Identifier: LGPL-2.1-or-later */
static VivePlaneSpan bgr_interior_span(VivePlaneSpan visible, int first, int rows,
                                       int stride, size_t bytes)
{
    if (!rows) return visible;
    VivePlaneSpan middle = vive_plane_span(rows, stride, bytes);
    middle.low += (ptrdiff_t)first * stride;
    return vive_plane_span_union(visible, middle);
}

static void ff_vive_bgr_mmx(const AVFrame *input, const AVFrame *output,
                            const uint8_t *src, uint8_t *y, uint8_t *u, uint8_t *v,
                            int w, int h, int ys, int cs, int ss, const int32_t *matrix)
{
    uint64_t middle, reads, luma, chroma, table;
    av_assert0(vive_swbgr_mmx_shape(w, h, &middle, &reads, &luma, &chroma, &table));
    int cr = (h + 1) / 2;
    VivePlaneSpan visible[] = { vive_plane_span(h, ss, 3 * (size_t)w), vive_plane_span(h, ys, w),
                               vive_plane_span(cr, cs, (w + 1u) / 2), vive_plane_span(cr, cs, (w + 1u) / 2) };
    VivePlaneSpan want[] = { bgr_interior_span(visible[0], 2, middle, ss, reads),
                            bgr_interior_span(visible[1], 2, middle, ys, luma),
                            bgr_interior_span(visible[2], 1, middle / 2, cs, chroma),
                            bgr_interior_span(visible[3], 1, middle / 2, cs, chroma) };
    const uint8_t *base[] = {src, y, u, v};
    FFViveBlockSpan planes[5] = {[4] = {(const uint8_t *)matrix, table}};
    ptrdiff_t low[4];
    int bounded = 0;
    for (int p = 0; p < 4; p++) {
        VivePlaneSpan span = vive_frame_plane_span(p ? output : input, p ? p - 1 : 0,
                                                  base[p], visible[p], want[p]);
        planes[p] = (FFViveBlockSpan){base[p] + span.low, span.len};
        low[p] = span.low;
        bounded |= !vive_plane_span_covers(span, want[p]);
    }
    FFViveSharedRows rows;
    uintptr_t state = ff_vive_shared_rows_open(&rows, planes, 14) < 0 ? (uintptr_t)&rows : 0;
    uint8_t bounds[64], scratch[8];
    if (bounded) {
        for (int p = 0; p < 4; p++) {
            AV_WL64(bounds + 16 * p, planes[p].at);
            AV_WL64(bounds + 16 * p + 8, planes[p].at + planes[p].size);
        }
    }
    av_assert0(vive_sws_bgr_mmx(rows.data, state ? 0 : rows.len, scratch, sizeof(scratch), NULL, 0,
                               state, w, h, planes[0].at - low[0], planes[1].at - low[1],
                               planes[2].at - low[2], planes[3].at - low[3], ss, ys, cs, cs,
                               HAVE_BIGENDIAN, planes[4].at, bounds, bounded ? sizeof(bounds) : 0));
    ff_vive_shared_rows_close(&rows, 14);
}
