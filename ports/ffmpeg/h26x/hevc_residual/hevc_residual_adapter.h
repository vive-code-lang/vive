/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavcodec/defs.h"
#ifdef VIVE_HEVC_RESIDUAL_LOCAL
#include VIVE_HEVC_RESIDUAL_LOCAL
#else
#include "hevc_residual.h"
#endif
#if !CONFIG_LIBVIVE_HEVC_QUANT
#include <hevc_quant_adapter.h>
#endif
#if !CONFIG_LIBVIVE_HEVC_CROSS
#include <hevc_cross_adapter.h>
#endif

static void checked_hevc_residual(HEVCLocalContext *lc, const HEVCPPS *pps,
                                  int x0, int y0, int log_n, enum ScanType scan, int c_idx)
{
    const HEVCSPS *sps = pps->sps;
    const HEVCContext *s = lc->parent;
    const int n = 1 << log_n, cells = n*n;
    const int bypass = lc->cu.cu_transquant_bypass_flag, intra = lc->cu.pred_mode == MODE_INTRA;
    const int mode = c_idx ? lc->tu.intra_pred_mode_c : lc->tu.intra_pred_mode;
    int16_t *coeffs = (int16_t *)(c_idx ? lc->edge_emu_buffer2 : lc->edge_emu_buffer);
    int16_t line[32];
    int64_t levels[MAX_TB_SIZE*MAX_TB_SIZE];
    uint16_t positions[MAX_TB_SIZE*MAX_TB_SIZE];
    uint8_t errors[MAX_TB_SIZE*MAX_TB_SIZE];
    CABACContext *cc = &lc->cc;
    const ptrdiff_t available = cc->bytestream_end - cc->bytestream;
    uint64_t low, range, next, count, x, y, skip, rdpcm, dir, diagnostics;
    const size_t coeff_bytes = cells*sizeof(*coeffs);
    av_assert0(vive_hevc_residual_read(cc->bytestream, available + AV_INPUT_BUFFER_PADDING_SIZE,
        lc->cabac_state, sizeof(lc->cabac_state), lc->stat_coeff, sizeof(lc->stat_coeff),
        (uint8_t *)coeffs, coeff_bytes, (uint8_t *)levels, cells*sizeof(*levels),
        (uint8_t *)positions, cells*sizeof(*positions), errors, cells, (unsigned)cc->low,
        cc->range, FFMAX(0,available), UNCHECKED_BITSTREAM_READER, TRANSFORM_SKIP_FLAG_OFFSET,
        log_n, c_idx, scan, HAVE_BIGENDIAN, bypass, intra, mode, pps->transform_skip_enabled_flag,
        pps->log2_max_transform_skip_block_size, sps->explicit_rdpcm_enabled,
        sps->implicit_rdpcm_enabled, sps->transform_skip_context_enabled,
        sps->persistent_rice_adaptation_enabled, pps->sign_data_hiding_flag, &low, &range,
        &next, &count, &x, &y, &skip, &rdpcm, &dir, &diagnostics));
    cc->low = low;
    cc->range = range;
    cc->bytestream += next;
    for (unsigned i = 0; i < diagnostics; i++)
        av_log(lc->logctx, AV_LOG_ERROR, "CABAC_MAX_BIN : %d\n", errors[i]);

    FFViveHEVCQuant quant = prepare_quant(lc, pps, log_n, c_idx, skip);
    scatter_quant(&quant, levels, positions, count, coeffs, log_n);
    av_assert0(vive_hevc_residual_transform((uint8_t *)coeffs, coeff_bytes,
        (uint8_t *)line, sizeof(line), log_n, sps->bit_depth, HAVE_BIGENDIAN, c_idx,
        bypass, intra, mode, skip, rdpcm, dir, sps->implicit_rdpcm_enabled,
        sps->transform_skip_rotation_enabled, x, y));
    if (lc->tu.cross_pf)
        cross_plane((const int16_t *)lc->edge_emu_buffer, coeffs, n, lc->tu.res_scale_val, 1);

    ptrdiff_t stride = s->cur_frame->f->linesize[c_idx];
    uint8_t *dst = s->cur_frame->f->data[c_idx] + (y0 >> sps->vshift[c_idx])*stride +
                   ((x0 >> sps->hshift[c_idx]) << sps->pixel_shift);
    s->hevcdsp.add_residual[log_n-2](dst, coeffs, stride);
}
