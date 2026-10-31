/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_planes_exports.h"

typedef struct WvPlaneJob {
    WavpackFrameContext *s;
    void *left, *right;
    int format;
} WvPlaneJob;

bool ff_vive_wv_render_pcm(uint64_t job, uint64_t stereo, uint64_t *code)
{
    WvPlaneJob *p = (WvPlaneJob *)(uintptr_t)job;
    *code = wv_unpack_pcm(p->s, &p->s->gb, p->left, stereo ? p->right : NULL, p->format);
    return true;
}

#define DSD_PLANE_ADAPTER(name, routine)                                             \
    bool ff_vive_wv_render_##name(uint64_t job, uint64_t stereo, uint64_t *code)      \
    {                                                                                \
        WvPlaneJob *p = (WvPlaneJob *)(uintptr_t)job;                                 \
        *code = routine(p->s, p->left, stereo ? p->right : NULL);                    \
        return true;                                                                 \
    }
DSD_PLANE_ADAPTER(raw, wv_unpack_dsd_copy)
DSD_PLANE_ADAPTER(fast, wv_unpack_dsd_fast)
DSD_PLANE_ADAPTER(high, wv_unpack_dsd_high)
#undef DSD_PLANE_ADAPTER
