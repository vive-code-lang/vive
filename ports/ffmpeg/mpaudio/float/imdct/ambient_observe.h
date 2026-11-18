/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Differential observer compiled inside the pinned float decoder only. */
#include <stdbool.h>
#include "../fenv/controls.h"

static void compare_imdct(MPADecodeContext *s, GranuleDef *g, float *out, float *history, int conceal)
{
    int controls = atoi(getenv("VIVE_IMDCT_MODE"));
    mpa_test_controls(controls >> 2, controls & 3);
    if (!getenv("VIVE_IMDCT_COMPARE")) {
        compute_imdct(s, g, out, history);
        return;
    }
    GranuleDef expected = *g;
    DECLARE_ALIGNED(32, float, prior)[576], samples[576];
    memcpy(prior,history,sizeof(prior));
    mpa_test_clear();
    feraiseexcept(FE_DIVBYZERO);
    compute_imdct(s,&expected,samples,prior);
    unsigned flags = mpa_test_status();
    mpa_test_controls(controls >> 2, controls & 3);
    mpa_test_clear();
    feraiseexcept(FE_DIVBYZERO);
    release_worker = -1;
    av_assert0(vive_mp3_float_hybrid(s, g, out, history));
    av_assert0(release_worker >= 0);
    av_assert0(mpa_test_status() == flags);
    av_assert0(!memcmp(g->sb_hybrid,expected.sb_hybrid,sizeof(g->sb_hybrid)));
    av_assert0(!memcmp(history,prior,sizeof(prior)));
    av_assert0(!memcmp(out,samples,sizeof(samples)));
    fprintf(stderr,"VIVE_AMBIENT_IMDCT %d %d %d %d\n",g->block_type,g->switch_point,conceal,release_worker);
}
