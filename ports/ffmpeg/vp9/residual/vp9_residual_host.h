/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_residual.h"
#include "vive_vpx_cursor.h"
#include "libavutil/avassert.h"

/* Present one plane's native tables and bounded contexts to the checked
 * transform walk. Each plane advances the same arithmetic decoder. */
static int vp9_decode_residual_planes(VP9TileData *td, int byte_samples)
{
    const VP9Context *s = td->s;
    const VP9Block *b = td->b;
    VPXRangeCoder *c = td->c;
    const int width8 = ff_vp9_bwh_tab[1][b->bs][0], height8 = ff_vp9_bwh_tab[1][b->bs][1];
    const int depth = byte_samples ? 8 : s->s.h.bpp;
    uint8_t cursor[32], tokens[32 * 32];
    int any = 0;
    for (unsigned plane = 0; plane < 3; ++plane) {
        const int uv = !!plane, tx = uv ? b->uvtx : b->tx;
        const int sh = uv ? s->ss_h : 0, sv = uv ? s->ss_v : 0;
        const int tx_table = tx + (!uv && s->s.h.lossless ? 4 : 0);
        const int samples = 16 << (2 * tx);
        const int above_at = (2 * td->col) >> sh, left_at = (2 * (td->row & 7)) >> sv;
        const size_t units = ((2 * width8) >> sh) * ((2 * height8) >> sv);
        const int16_t * const *scans = ff_vp9_scans[tx_table];
        const int16_t (* const *nb)[2] = ff_vp9_scans_nb[tx_table];
        const uint8_t *model = (const uint8_t *)s->prob.coef[tx][uv][!b->intra];
        uint8_t *above = uv ? s->above_uv_nnz_ctx[plane - 1] : s->above_y_nnz_ctx;
        uint8_t *left = uv ? td->left_uv_nnz_ctx[plane - 1] : td->left_y_nnz_ctx;
        uint8_t *output = (uint8_t *)(uv ? td->uvblock[plane - 1] : td->block);
        uint8_t *eob = uv ? td->uveob[plane - 1] : td->eob;
        const int16_t *q = s->s.h.segmentation.feat[b->seg_id].qmul[uv];
        const size_t available = vive_vpx_load_cursor(cursor, c);
        uint64_t nonempty;
#define SCAN(i) (const uint8_t *)scans[i], samples * sizeof(*scans[i]), \
                (const uint8_t *)nb[i], samples * sizeof(*nb[i])
        av_assert0(vive_vp9_residual_plane(c->buffer, available, model, sizeof(s->prob.coef[0][0][0]),
                   SCAN(0), SCAN(1), SCAN(2), b->mode, sizeof(b->mode),
                   (const uint8_t *)ff_vp9_intra_txfm_type, sizeof(ff_vp9_intra_txfm_type),
                   cursor, sizeof(cursor), tokens, samples, output, units * 16 * (byte_samples ? 2 : 4),
                   (uint8_t *)td->counts.coef[tx][uv][!b->intra], sizeof(td->counts.coef[0][0][0]),
                   (uint8_t *)td->counts.eob[tx][uv][!b->intra], sizeof(td->counts.eob[0][0][0]),
                   above + above_at, ((s->sb_cols * 16) >> sh) - above_at,
                   left + left_at, (16 >> sv) - left_at, eob, units,
                   HAVE_BIGENDIAN, depth, tx, b->bs > BS_8x8, uv, width8, height8,
                   s->cols - td->col, s->rows - td->row, sh, sv, q[0], q[1], &nonempty));
#undef SCAN
        vive_vpx_store_cursor(c, cursor);
        any |= nonempty;
    }
    return any;
}

static int decode_coeffs_8bpp(VP9TileData *td)
{
    return vp9_decode_residual_planes(td, 1);
}

static int decode_coeffs_16bpp(VP9TileData *td)
{
    return vp9_decode_residual_planes(td, 0);
}
