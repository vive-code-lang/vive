/* SPDX-License-Identifier: LGPL-2.1-or-later
 * MPEG-4 ALS decoder, copyright 2009 Thilo Borgmann. */
#include <stddef.h>
#include "als_decoder.h"

typedef struct ALSArray {
    size_t offset, element;
    int zero;
} ALSArray;

/* The checked workspace plan selects an element count. Native projections
 * supply the ABI's actual pointer slot, element width, and allocator. */
#define ALS_ARRAY(field, clear) { offsetof(ALSDecContext, field), sizeof(*((ALSDecContext *)0)->field), (clear) }
static const ALSArray als_arrays[] = {
    ALS_ARRAY(quant_cof, 0), ALS_ARRAY(lpc_cof, 0),
    ALS_ARRAY(quant_cof_buffer, 0), ALS_ARRAY(lpc_cof_buffer, 0),
    ALS_ARRAY(lpc_cof_reversed_buffer, 0),
    ALS_ARRAY(const_block, 0), ALS_ARRAY(shift_lsbs, 0), ALS_ARRAY(opt_order, 0),
    ALS_ARRAY(store_prev_samples, 0), ALS_ARRAY(use_ltp, 1), ALS_ARRAY(ltp_lag, 0),
    ALS_ARRAY(ltp_gain, 0), ALS_ARRAY(ltp_gain_buffer, 0),
    ALS_ARRAY(chan_data_buffer, 1), ALS_ARRAY(chan_data, 1), ALS_ARRAY(reverted_channels, 0),
    ALS_ARRAY(acf, 0), ALS_ARRAY(shift_value, 1), ALS_ARRAY(last_shift_value, 1),
    ALS_ARRAY(last_acf_mantissa, 1), ALS_ARRAY(raw_mantissa, 1),
    ALS_ARRAY(larray, 0), ALS_ARRAY(nbits, 0), ALS_ARRAY(mlz, 1),
    ALS_ARRAY(prev_raw_samples, 0), ALS_ARRAY(raw_buffer, 1), ALS_ARRAY(raw_samples, 0),
    ALS_ARRAY(crc_buffer, 0), ALS_ARRAY(sconf.chan_pos, 0),
};
#undef ALS_ARRAY

bool ff_vive_als_reserve(uint64_t h, uint64_t field, uint64_t count, uint64_t *ok)
{
    ALSDecContext *c = (void *)(uintptr_t)h;
    const ALSArray *a = &als_arrays[field];
    void *data = a->zero ? av_calloc(count, a->element) : av_malloc_array(count, a->element);
    memcpy((uint8_t *)c + a->offset, &data, sizeof(data));
    *ok = !!data;
    return true;
}

bool ff_vive_als_release(uint64_t h, uint64_t field)
{
    av_freep((uint8_t *)(uintptr_t)h + als_arrays[field].offset);
    return true;
}
bool ff_vive_als_bind_row(uint64_t h, uint64_t group, uint64_t index, uint64_t stride)
{
    ALSDecContext *c = (void *)(uintptr_t)h;
    size_t at = index * stride;
    switch (group) {
    case 0:
        c->quant_cof[index] = c->quant_cof_buffer + at;
        c->lpc_cof[index] = c->lpc_cof_buffer + at;
        break;
    case 1: c->ltp_gain[index] = c->ltp_gain_buffer + at; break;
    case 2: c->chan_data[index] = c->chan_data_buffer + at; break;
    case 3: c->raw_samples[index] = c->raw_buffer + c->sconf.max_order + at; break;
    }
    return true;
}
bool ff_vive_als_reserve_plane(uint64_t h, uint64_t channel, uint64_t samples, uint64_t *ok)
{
    ALSDecContext *c = (void *)(uintptr_t)h;
    c->raw_mantissa[channel] = av_calloc(samples, sizeof(**c->raw_mantissa));
    *ok = !!c->raw_mantissa[channel];
    return true;
}
bool ff_vive_als_release_plane(uint64_t h, uint64_t channel)
{
    ALSDecContext *c = (void *)(uintptr_t)h;
    av_freep(&c->raw_mantissa[channel]);
    return true;
}
bool ff_vive_als_mlz_open(uint64_t h, uint64_t *code)
{
    ALSDecContext *c = (void *)(uintptr_t)h;
    int ret = ff_mlz_init_dict(c->avctx, c->mlz);
    if (ret >= 0) ff_mlz_flush_dict(c->mlz);
    *code = (int64_t)ret;
    return true;
}
bool ff_vive_als_mlz_close(uint64_t h)
{
    ALSDecContext *c = (void *)(uintptr_t)h;
    if (c->mlz) {
        av_freep(&c->mlz->dict);
        av_freep(&c->mlz);
    }
    return true;
}
bool ff_vive_als_bgmc_open(uint64_t h, uint64_t *code)
{
    ALSDecContext *c = (void *)(uintptr_t)h;
    *code = (int64_t)ff_bgmc_init(c->avctx, &c->bgmc_lut, &c->bgmc_lut_status);
    return true;
}
bool ff_vive_als_bgmc_close(uint64_t h)
{
    ALSDecContext *c = (void *)(uintptr_t)h;
    ff_bgmc_end(&c->bgmc_lut, &c->bgmc_lut_status);
    return true;
}
bool ff_vive_als_read_config(uint64_t h, uint64_t *code)
{
    *code = (int64_t)read_specific_config((void *)(uintptr_t)h);
    return true;
}
bool ff_vive_als_parameters(uint64_t h, uint64_t *channels, uint64_t *rate, uint64_t *resolution,
                            uint64_t *floating, uint64_t *multi, uint64_t *bgmc, uint64_t *rls,
                            uint64_t *order, uint64_t *frame, uint64_t *swapped_crc)
{
    ALSDecContext *c = (void *)(uintptr_t)h;
    ALSSpecificConfig *s = &c->sconf;
    *channels = c->avctx->ch_layout.nb_channels;
    *rate = c->avctx->sample_rate;
    *resolution = s->resolution;
    *floating = s->floating;
    *multi = s->mc_coding;
    *bgmc = s->bgmc;
    *rls = s->rlslms;
    *order = s->max_order;
    *frame = s->frame_length;
    *swapped_crc = HAVE_BIGENDIAN != s->msb_first && s->crc_enabled &&
                   (c->avctx->err_recognition & (AV_EF_CRCCHECK|AV_EF_CAREFUL));
    return true;
}
bool ff_vive_als_set_format(uint64_t h, uint64_t bits, uint64_t storage, uint64_t floating)
{
    ALSDecContext *c = (void *)(uintptr_t)h;
    c->avctx->sample_fmt = floating ? AV_SAMPLE_FMT_FLT :
                           storage == 16 ? AV_SAMPLE_FMT_S16 : AV_SAMPLE_FMT_S32;
    c->avctx->bits_per_raw_sample = bits;
    return true;
}
bool ff_vive_als_set_precision(uint64_t h, uint64_t rice, uint64_t lag)
{
    ALSDecContext *c = (void *)(uintptr_t)h;
    c->s_max = rice;
    c->ltp_lag_length = lag;
    return true;
}
bool ff_vive_als_open_note(uint64_t h, uint64_t reason, uint64_t arg)
{
    ALSDecContext *c = (void *)(uintptr_t)h;
    switch (reason) {
    case 0: av_log(c->avctx, AV_LOG_ERROR, "Missing required ALS extradata.\n"); break;
    case 1: av_log(c->avctx, AV_LOG_ERROR, "Reading ALSSpecificConfig failed.\n"); break;
    case 2: avpriv_report_missing_feature(c->avctx, "Adaptive RLS-LMS prediction"); break;
    case 3: av_log(c->avctx, AV_LOG_ERROR, "Allocating buffer memory failed.\n"); break;
    case 4: av_log(c->avctx, AV_LOG_ERROR, "Bits per raw sample %d larger than 32.\n", (int)arg); break;
    }
    return true;
}

static av_cold int decode_init(AVCodecContext *av)
{
    ALSDecContext *c = av->priv_data;
    uint64_t code;
    c->avctx = av;
    return vive_als_open((uintptr_t)c, !!av->extradata, (int64_t)AVERROR_INVALIDDATA,
                         (int64_t)AVERROR_PATCHWELCOME, (int64_t)AVERROR(ENOMEM), &code) ?
           (int)code : AVERROR_INVALIDDATA;
}

static av_cold int decode_end(AVCodecContext *av)
{
    ALSDecContext *c = av->priv_data;
    return vive_als_close((uintptr_t)c, av->ch_layout.nb_channels, !!c->raw_mantissa) ? 0 : AVERROR_INVALIDDATA;
}

static av_cold void flush(AVCodecContext *av)
{
    ALSDecContext *c = av->priv_data;
    vive_als_reset((uint8_t *)&c->frame_id, sizeof(c->frame_id), HAVE_BIGENDIAN);
}
