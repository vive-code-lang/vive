/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_HEVC_FILTER_SCHEDULE_LOCAL
#include VIVE_HEVC_FILTER_SCHEDULE_LOCAL
#else
#include "hevc_filter_schedule.h"
#endif
#include "libavutil/intreadwrite.h"

static void ff_vive_hevc_run_filters(HEVCLocalContext *lc, const HEVCLayerContext *l,
                                     const HEVCPPS *pps, int x, int y, int side, int neighborhood)
{
    const HEVCContext *s = lc->parent;
    const HEVCSPS *sps = pps->sps;
    /* At a bottom-right CTB: one deblock, four SAOs, two row notifications. */
    uint8_t actions[7 * 12];
    uint64_t used;
    av_assert0(vive_hevc_filter_schedule(actions, sizeof(actions), x, y, side, sps->width,
               sps->height, s->avctx->skip_loop_filter, s->nal_unit_type, s->sh.slice_type,
               sps->sao_enabled, s->avctx->active_thread_type & FF_THREAD_FRAME, neighborhood, &used));
    for (size_t at = 0; at < used; at += 12) {
        const int kind = AV_RL32(actions + at), tx = AV_RL32(actions + at + 4), ty = AV_RL32(actions + at + 8);
        switch (kind) {
        case 1: deblocking_filter_CTB(s, l, pps, sps, tx, ty); break;
        case 2: sao_filter_CTB(lc, l, s, pps, sps, tx, ty); break;
        case 3: ff_progress_frame_report(&s->cur_frame->tf, ty); break;
        case 4: ff_hevc_hls_filter(lc, l, pps, tx, ty, side); break;
        }
    }
}

void ff_hevc_hls_filter(HEVCLocalContext *lc, const HEVCLayerContext *l, const HEVCPPS *pps,
                        int x, int y, int ctb_size)
{
    ff_vive_hevc_run_filters(lc, l, pps, x, y, ctb_size, 0);
}

void ff_hevc_hls_filters(HEVCLocalContext *lc, const HEVCLayerContext *l, const HEVCPPS *pps,
                         int x, int y, int ctb_size)
{
    ff_vive_hevc_run_filters(lc, l, pps, x, y, ctb_size, 1);
}
