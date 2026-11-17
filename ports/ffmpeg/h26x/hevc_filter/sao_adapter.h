/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "hevc_filter.h"
#include "deblock_adapter.h"

/* FFmpeg passes the first displayed row with a signed pitch. A checked view
 * starts at the lowest physical address and carries that first row's index. */
typedef struct ViveSAOPlane {
    ptrdiff_t origin;
    size_t length;
} ViveSAOPlane;

static ViveSAOPlane vive_sao_plane(ptrdiff_t pitch, int row_size, int height)
{
    ptrdiff_t last = (height - 1) * pitch;
    return (ViveSAOPlane){ last < 0 ? -last : 0, (size_t)(last < 0 ? -last : last) + row_size };
}

static void vive_sao_band(uint8_t *dst, const uint8_t *src, ptrdiff_t ds, ptrdiff_t ss,
                          const int16_t *offsets, int first, int w, int h, int depth)
{
    const int unit = 1 + (depth > 8);
    const ViveSAOPlane d = vive_sao_plane(ds, w * unit, h);
    const ViveSAOPlane s = vive_sao_plane(ss, w * unit, h);
    const int inplace = src == dst && ss == ds;
    av_assert0(vive_hevc_sao_band(inplace ? NULL : src - s.origin, inplace ? 0 : s.length,
               dst - d.origin, d.length, (const uint8_t *)offsets, 5 * sizeof(*offsets),
               s.origin, d.origin, ss, ds, w, h, depth, HAVE_BIGENDIAN, first));
}

static void vive_sao_edge(uint8_t *dst, const uint8_t *src, ptrdiff_t ds,
                          const int16_t *offsets, int direction, int w, int h, int depth)
{
    const int unit = 1 + (depth > 8);
    const int ss = 2 * MAX_PB_SIZE + AV_INPUT_BUFFER_PADDING_SIZE;
    const ViveSAOPlane d = vive_sao_plane(ds, w * unit, h);
    const size_t origin = ss + unit, size = (h + 1) * ss + (w + 2) * unit;
    av_assert0(vive_hevc_sao_edge(src - origin, size, dst - d.origin, d.length,
               (const uint8_t *)offsets, 5 * sizeof(*offsets), origin, d.origin, ss, ds,
               w, h, depth, HAVE_BIGENDIAN, direction));
}

static void vive_sao_restore(uint8_t *dst, const uint8_t *src, ptrdiff_t ds, ptrdiff_t ss,
                             const SAOParams *sao, const int *borders, int w, int h, int component,
                             const uint8_t *vertical, const uint8_t *horizontal, const uint8_t *diagonal,
                             int depth, int restore)
{
    const int unit = 1 + (depth > 8);
    const ViveSAOPlane d = vive_sao_plane(ds, w * unit, h);
    const ViveSAOPlane s = vive_sao_plane(ss, w * unit, h);
    unsigned flags = 0;
    for (int i = 0; i < 4; i++)
        flags |= !!borders[i] << i;
    if (restore) {
        for (int i = 0; i < 2; i++) {
            flags |= !!vertical[i] << (4 + i);
            flags |= !!horizontal[i] << (6 + i);
        }
        for (int i = 0; i < 4; i++)
            flags |= !!diagonal[i] << (8 + i);
    }
    av_assert0(vive_hevc_sao_restore(src - s.origin, s.length, dst - d.origin, d.length,
               s.origin, d.origin, ss, ds, w, h, depth, HAVE_BIGENDIAN,
               sao->eo_class[component], (int64_t)sao->offset_val[component][0], flags));
}

#define VIVE_SAO_RESTORE(D, R) \
static void vive_sao_restore_##D##_##R(uint8_t *dst, const uint8_t *src, ptrdiff_t ds, ptrdiff_t ss, \
    const SAOParams *sao, const int *borders, int w, int h, int c, const uint8_t *v, const uint8_t *hor, \
    const uint8_t *diag) \
{ vive_sao_restore(dst, src, ds, ss, sao, borders, w, h, c, v, hor, diag, D, R); }

#define VIVE_SAO_DEPTH(D) \
static void vive_sao_band_##D(uint8_t *dst, const uint8_t *src, ptrdiff_t ds, ptrdiff_t ss, \
    const int16_t *offset, int first, int w, int h) \
{ vive_sao_band(dst, src, ds, ss, offset, first, w, h, D); } \
static void vive_sao_edge_##D(uint8_t *dst, const uint8_t *src, ptrdiff_t ds, \
    const int16_t *offset, int eo, int w, int h) \
{ vive_sao_edge(dst, src, ds, offset, eo, w, h, D); } \
VIVE_SAO_RESTORE(D, 0) VIVE_SAO_RESTORE(D, 1)

VIVE_SAO_DEPTH(8)
VIVE_SAO_DEPTH(9)
VIVE_SAO_DEPTH(10)
VIVE_SAO_DEPTH(12)

#define VIVE_SAO_INSTALL(D) \
    for (int i = 0; i < 5; i++) { \
        dsp->sao_band_filter[i] = vive_sao_band_##D; \
        dsp->sao_edge_filter[i] = vive_sao_edge_##D; \
    } \
    dsp->sao_edge_restore[0] = vive_sao_restore_##D##_0; \
    dsp->sao_edge_restore[1] = vive_sao_restore_##D##_1;

static void ff_vive_hevc_filter_init(HEVCDSPContext *dsp, int depth)
{
    switch (depth) {
    case 9:  VIVE_SAO_INSTALL(9) break;
    case 10: VIVE_SAO_INSTALL(10) break;
    case 12: VIVE_SAO_INSTALL(12) break;
    default: VIVE_SAO_INSTALL(8) break;
    }
    ff_vive_hevc_deblock_init(dsp, depth);
}

#undef VIVE_SAO_INSTALL
#undef VIVE_SAO_DEPTH
#undef VIVE_SAO_RESTORE
