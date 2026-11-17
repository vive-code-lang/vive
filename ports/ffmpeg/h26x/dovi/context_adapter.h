/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stdint.h>
#include <vive_dovi.h>

bool ff_vive_dvctx_copy_picture(uint64_t, uint64_t);
bool ff_vive_dvctx_color(uint64_t, uint64_t);
bool ff_vive_dvctx_map(uint64_t, uint64_t, uint64_t);
bool ff_vive_dvctx_extensions(uint64_t, uint64_t);
bool ff_vive_dvctx_clear_picture(uint64_t);
bool ff_vive_dvctx_discard_stream(uint64_t);

static inline DOVIContext *dv_context(uint64_t ctx)
{
    return (DOVIContext *)(uintptr_t)ctx;
}

bool ff_vive_dvctx_copy_picture(uint64_t dst, uint64_t src)
{
    DOVIContext *d = dv_context(dst);
    const DOVIContext *s = dv_context(src);
    d->logctx  = s->logctx;
    d->cfg     = s->cfg;
    d->header  = s->header;
    d->mapping = s->mapping;
    d->color   = s->color;
    return true;
}

bool ff_vive_dvctx_color(uint64_t dst, uint64_t src)
{
    av_refstruct_replace(&dv_context(dst)->dm, src ? dv_context(src)->dm : NULL);
    return true;
}

bool ff_vive_dvctx_map(uint64_t dst, uint64_t src, uint64_t i)
{
    av_refstruct_replace(&dv_context(dst)->vdr[i], src ? dv_context(src)->vdr[i] : NULL);
    return true;
}

bool ff_vive_dvctx_extensions(uint64_t dst, uint64_t src)
{
    av_refstruct_replace(&dv_context(dst)->ext_blocks, src ? dv_context(src)->ext_blocks : NULL);
    return true;
}

bool ff_vive_dvctx_clear_picture(uint64_t ctx)
{
    DOVIContext *s = dv_context(ctx);
    s->enable = 0;
    s->header = (AVDOVIRpuDataHeader){ 0 };
    s->mapping = NULL;
    s->color = NULL;
    return true;
}

bool ff_vive_dvctx_discard_stream(uint64_t ctx)
{
    DOVIContext *s = dv_context(ctx);
    av_freep(&s->rpu_buf);
    s->rpu_buf_sz = 0;
    s->cfg = (AVDOVIDecoderConfigurationRecord){ 0 };
    return true;
}

void ff_dovi_ctx_unref(DOVIContext *s)
{
    vive_dovi_context_reset((uintptr_t)s, FF_ARRAY_ELEMS(s->vdr), 0);
}

av_cold void ff_dovi_ctx_flush(DOVIContext *s)
{
    vive_dovi_context_reset((uintptr_t)s, FF_ARRAY_ELEMS(s->vdr), 1);
}

void ff_dovi_ctx_replace(DOVIContext *s, const DOVIContext *src)
{
    vive_dovi_context_replace((uintptr_t)s, (uintptr_t)src, FF_ARRAY_ELEMS(s->vdr));
}

int ff_dovi_guess_profile_hevc(const AVDOVIRpuDataHeader *h)
{
    uint64_t profile;
    vive_dovi_hevc_profile(h->vdr_rpu_profile, h->bl_video_full_range_flag,
                           h->el_spatial_resampling_filter_flag, h->disable_residual_flag,
                           h->vdr_bit_depth, &profile);
    return profile;
}
