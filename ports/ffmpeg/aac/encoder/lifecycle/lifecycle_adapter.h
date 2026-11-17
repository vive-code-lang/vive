/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "lifecycle_abi.h"

static AACEncContext *encoder_resources(uint64_t ref) { return (void *)(uintptr_t)ref; }
bool ff_vive_aacr_fdsp(uint64_t ref, uint64_t bitexact, uint64_t *ok)
{
    AACEncContext *s = encoder_resources(ref);
    s->fdsp = avpriv_float_dsp_alloc(bitexact);
    *ok = !!s->fdsp;
    return true;
}
bool ff_vive_aacr_mdct(uint64_t ref, uint64_t short_transform, uint64_t extent, uint64_t gain,
                       uint64_t *status)
{
    AACEncContext *s = encoder_resources(ref);
    float scale = av_int2float(gain);
    *status = av_tx_init(short_transform ? &s->mdct128 : &s->mdct1024,
                         short_transform ? &s->mdct128_fn : &s->mdct1024_fn,
                         AV_TX_FLOAT_MDCT, 0, extent, &scale, 0);
    return true;
}
bool ff_vive_aacr_bins(uint64_t ref, uint64_t count, uint64_t *ok)
{
    AACEncContext *s = encoder_resources(ref);
    *ok = !!FF_ALLOCZ_TYPED_ARRAY(s->buffer.samples, count);
    return true;
}
bool ff_vive_aacr_elements(uint64_t ref, uint64_t count, uint64_t *ok)
{
    AACEncContext *s = encoder_resources(ref);
    *ok = !!FF_ALLOCZ_TYPED_ARRAY(s->cpe, count);
    return true;
}
bool ff_vive_aacr_plane(uint64_t ref, uint64_t plane, uint64_t offset)
{
    AACEncContext *s = encoder_resources(ref);
    s->planar_samples[plane] = s->buffer.samples + offset;
    return true;
}
bool ff_vive_aacr_drop_mdct(uint64_t ref, uint64_t short_transform)
{
    AACEncContext *s = encoder_resources(ref);
    av_tx_uninit(short_transform ? &s->mdct128 : &s->mdct1024);
    return true;
}
bool ff_vive_aacr_drop_psy(uint64_t ref) { ff_psy_end(&encoder_resources(ref)->psy); return true; }
bool ff_vive_aacr_drop_lpc(uint64_t ref) { ff_lpc_end(&encoder_resources(ref)->lpc); return true; }
bool ff_vive_aacr_free(uint64_t ref, uint64_t which)
{
    AACEncContext *s = encoder_resources(ref);
    void *fields[] = { &s->buffer.samples, &s->cpe, &s->fdsp };
    av_freep(fields[which]);
    return true;
}
bool ff_vive_aacr_close_queue(uint64_t ref) { ff_af_queue_close(&encoder_resources(ref)->afq); return true; }

static int checked_dsp_init(AVCodecContext *avctx, AACEncContext *s)
{
    uint64_t status;
    av_assert0(vive_aacr_dsp((uintptr_t)s, avctx->flags & AV_CODEC_FLAG_BITEXACT, AVERROR(ENOMEM), &status));
    return (int)status;
}
static int checked_buffers_init(AACEncContext *s)
{
    uint64_t status;
    av_assert0(vive_aacr_buffers((uintptr_t)s, s->channels, s->chan_map[0], AVERROR(ENOMEM), &status));
    return (int)status;
}
static int checked_encoder_close(AVCodecContext *avctx)
{
    AACEncContext *s = avctx->priv_data;
    uint64_t average;
    av_assert0(vive_aacr_average(av_float2int(s->lambda_sum), s->lambda_count, &average));
    av_log(avctx, AV_LOG_INFO, "Qavg: %.3f\n", av_int2float(average));
    av_assert0(vive_aacr_release((uintptr_t)s));
    return 0;
}
