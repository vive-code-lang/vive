/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP3/VP4, Copyright (C) 2003-2004 the FFmpeg project, 2019 Peter Ross. */
bool ff_vp3_share_frame(uint64_t dst, uint64_t src, uint64_t slot)
{
    Vp3DecodeContext *d = (void *)(uintptr_t)dst;
    const Vp3DecodeContext *s = (void *)(uintptr_t)src;
    if (slot) ff_progress_frame_replace(&d->golden_frame, &s->golden_frame);
    else ff_progress_frame_replace(&d->current_frame, &s->current_frame);
    return true;
}

bool ff_vp3_thread_quant(uint64_t dst, uint64_t src, uint64_t slot)
{
    Vp3DecodeContext *d = (void *)(uintptr_t)dst;
    const Vp3DecodeContext *s = (void *)(uintptr_t)src;
    memcpy(&d->qmat[slot], &s->qmat[slot], sizeof(s->qmat[slot]));
    return true;
}

bool ff_vp3_thread_bounds(uint64_t dst, uint64_t src)
{
    Vp3DecodeContext *d = (void *)(uintptr_t)dst;
    const Vp3DecodeContext *s = (void *)(uintptr_t)src;
    memcpy(d->bounding_values_array, s->bounding_values_array, sizeof(s->bounding_values_array));
    return true;
}

bool ff_vp3_thread_params(uint64_t dst, uint64_t src)
{
    Vp3DecodeContext *d = (void *)(uintptr_t)dst;
    const Vp3DecodeContext *s = (void *)(uintptr_t)src;
    memcpy(d->qps, s->qps, sizeof(s->qps));
    d->nqps = s->nqps;
    return true;
}

static int vp3_update_thread_context(AVCodecContext *dst, const AVCodecContext *src)
{
    Vp3DecodeContext *d = dst->priv_data;
    const Vp3DecodeContext *s = src->priv_data;
    return vive_vp3_sync((uintptr_t)d, (uintptr_t)s, d == s, HAVE_BIGENDIAN,
                         VP3_RO(d->qps), VP3_RO(s->qps)) ? 0 : AVERROR_BUG;
}
