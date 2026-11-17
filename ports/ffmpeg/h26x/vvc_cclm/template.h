/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <h26x_pixel_plane.h>
#include <vive_vvc_cclm.h>

static void FUNC(intra_cclm_pred)(const VVCLocalContext *lc, int x0, int y0, int width, int height)
{
    const VVCFrameContext *fc = lc->fc;
    const VVCSPS *sps = fc->ps.sps;
    const int mode = lc->cu->intra_pred_mode_c;
    const int top = ff_vvc_get_top_available(lc, x0, y0, 1, 0);
    const int left = ff_vvc_get_left_available(lc, x0, y0, 1, 0);
    uint64_t x, y, w, h, ask_top, ask_left;
    FFVivePixelPlane plane[3];
    ptrdiff_t stride[3];
    uint8_t samples[3 * 4 * sizeof(uint64_t)];
    av_assert0(vive_vvc_cclm_requests(x0, y0, width, height, sps->hshift[1], sps->vshift[1],
                                     mode, top, left, &x, &y, &w, &h, &ask_top, &ask_left));
    const int nt = ask_top ? ff_vvc_get_top_available(lc, x, y, ask_top, 1) : 0;
    const int nl = ask_left ? ff_vvc_get_left_available(lc, x, y, ask_left, 1) : 0;
    for (int i = 0; i < 3; i++) {
        stride[i] = fc->frame->linesize[i] / (ptrdiff_t)sizeof(pixel);
        plane[i] = ff_vive_pixel_plane(fc->frame->data[i], AV_CEIL_RSHIFT(fc->ps.pps->width, sps->hshift[i]),
                                      AV_CEIL_RSHIFT(fc->ps.pps->height, sps->vshift[i]), stride[i], sizeof(pixel));
    }
    av_assert0(vive_vvc_cclm_predict(plane[0].data, plane[0].bytes, plane[1].data, plane[1].bytes,
                                    plane[2].data, plane[2].bytes, samples, sizeof(samples),
                                    plane[0].origin, plane[1].origin, plane[2].origin, stride[0], stride[1], stride[2],
                                    x0, y0, x, y, w, h, sps->hshift[1], sps->vshift[1], sps->hshift[2], sps->vshift[2],
                                    sps->ctb_log2_size_y, top, left, nt, nl, mode,
                                    sps->r->sps_chroma_vertical_collocated_flag, BIT_DEPTH, HAVE_BIGENDIAN));
}
