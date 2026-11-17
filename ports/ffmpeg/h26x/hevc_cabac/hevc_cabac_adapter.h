/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavcodec/defs.h"
#ifdef VIVE_HEVC_CABAC_LOCAL
#include VIVE_HEVC_CABAC_LOCAL
#else
#include "hevc_cabac.h"
#endif

#include <h26x_cabac_binary.h>
#undef skip_bytes
#define skip_bytes(c, n) ff_vive_cabac_skip(c, n)

#define FF_VIVE_SYNTAX_INPUT(lc,input) (input).data, (input).size, (lc)->cabac_state, \
    sizeof((lc)->cabac_state), (unsigned)(lc)->cc.low, (lc)->cc.range
#define FF_VIVE_SYNTAX_END(input) (input).end, ff_vive_cabac_read_mode()

enum FFViveHEVCTransformContext {
    FF_VIVE_SPLIT_TRANSFORM, FF_VIVE_CODED_BLOCK, FF_VIVE_COMPONENT_FLAG,
};

typedef bool (*FFViveSyntax)(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t *, uint64_t *, uint64_t *, uint64_t *);

static inline int ff_vive_syntax(HEVCLocalContext *lc, unsigned base, unsigned a, unsigned b,
                                unsigned d, FFViveSyntax worker)
{
    FFCabacView input = ff_vive_cabac_input(&lc->cc);
    uint64_t low, range, count, result;
    av_assert0(worker(FF_VIVE_SYNTAX_INPUT(lc,input), base, a, b, d, FF_VIVE_SYNTAX_END(input),
                      &low, &range, &count, &result));
    ff_vive_cabac_advance(&lc->cc, low, range, count);
    return result;
}


static int ff_vive_grid(HEVCLocalContext *lc, uint8_t *table, size_t size, int base,
                        int x, int y, int within_x, int within_y, int unit_log,
                        uint64_t mask, int width, int threshold)
{
    FFCabacView input = ff_vive_cabac_input(&lc->cc);
    uint64_t low, range, count, value;
    av_assert0(vive_hevc_grid_syntax(input.data, input.size, lc->cabac_state, sizeof(lc->cabac_state),
               table, size, (unsigned)lc->cc.low, lc->cc.range, base, x, y, within_x, within_y,
               unit_log, mask, width, lc->ctb_left_flag, lc->ctb_up_flag, threshold,
               FF_VIVE_SYNTAX_END(input), &low, &range, &count, &value));
    ff_vive_cabac_advance(&lc->cc, low, range, count);
    return value;
}
