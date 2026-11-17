/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_sbr.h>

static void sbr_make_f_tablelim(SpectralBandReplication *s)
{
    uint8_t boundaries[7];
    uint64_t count;
    vive_aac_sbr_limiter((uint8_t *)s->f_tablelow, sizeof(s->f_tablelow),
                         (uint8_t *)s->f_tablelim, sizeof(s->f_tablelim),
                         s->patch_num_subbands, sizeof(s->patch_num_subbands),
                         boundaries, sizeof(boundaries), s->n[0], s->num_patches,
                         s->kx[1], s->bs_limiter_bands, USE_FIXED, HAVE_BIGENDIAN, &count);
    s->n_lim = count;
}

static int sbr_make_f_master(AACDecContext *ac, SpectralBandReplication *s, SpectrumParameters *p)
{
    uint8_t first[sizeof(s->f_master)], second[sizeof(s->f_master)];
    uint64_t lo, mid, hi, n, reason, arg, extra;
    if (!vive_aac_sbr_master((const uint8_t *)sbr_offset, sizeof(sbr_offset),
                             (uint8_t *)s->f_master, sizeof(s->f_master),
                             first, sizeof(first), second, sizeof(second),
                             s->sample_rate, p->bs_start_freq, p->bs_stop_freq,
                             p->bs_freq_scale, p->bs_alter_scale, s->spectrum_params.bs_xover_band,
                             s->k[0], s->k[1], s->k[2], s->n_master, USE_FIXED, HAVE_BIGENDIAN,
                             &lo, &mid, &hi, &n, &reason, &arg, &extra))
        return -1;
    s->k[0] = lo;
    s->k[1] = mid;
    s->k[2] = hi;
    s->n_master = n;
    if (reason) {
        static const char *const errors[] = {
            "Unsupported sample rate for SBR: %d\n", "Invalid bs_stop_freq: %d\n",
            "Invalid bitstream, too many QMF subbands: %d\n", "Invalid n_master: %d\n",
            "Invalid bitstream, crossover band index beyond array bounds: %d\n",
            "Invalid num_bands_0: %d\n", "Invalid vDk0[%d]: %d\n", "Invalid vDk1[%d]: %d\n",
        };
        av_log(ac->avctx, AV_LOG_ERROR, errors[reason - 1], (int)arg, (int)extra);
        return -1;
    }
    return 0;
}

static int sbr_derive_bands(AACDecContext *ac, SpectralBandReplication *s)
{
    uint64_t hi, lo, kx, span, nq, reason, arg;
    if (!vive_aac_sbr_derived((uint8_t *)s->f_master, sizeof(s->f_master),
                              (uint8_t *)s->f_tablehigh, sizeof(s->f_tablehigh),
                              (uint8_t *)s->f_tablelow, sizeof(s->f_tablelow),
                              (uint8_t *)s->f_tablenoise, sizeof(s->f_tablenoise),
                              s->n_master, s->spectrum_params.bs_xover_band, s->k[2],
                              s->spectrum_params.bs_noise_bands, s->n_q, USE_FIXED, HAVE_BIGENDIAN,
                              &hi, &lo, &kx, &span, &nq, &reason, &arg))
        return -1;
    s->n[1] = hi;
    s->n[0] = lo;
    s->m[1] = span;
    s->kx[1] = kx;
    if (reason) {
        static const char *const errors[] = { "Stop frequency border too high: %d\n",
            "Start frequency border too high: %d\n", "Too many noise floor scale factors: %d\n" };
        if (reason == 3)
            s->n_q = arg;
        av_log(ac->avctx, AV_LOG_ERROR, errors[reason - 1], (int)arg);
    }
    s->n_q = nq;
    return reason ? -1 : 0;
}

static int sbr_hf_calc_npatches(AACDecContext *ac, SpectralBandReplication *s)
{
    uint64_t count, reason;
    if (!vive_aac_sbr_patches((uint8_t *)s->f_master, sizeof(s->f_master),
                              s->patch_num_subbands, sizeof(s->patch_num_subbands),
                              s->patch_start_subband, sizeof(s->patch_start_subband),
                              s->sample_rate, s->k[0], s->kx[1], s->m[1], s->n_master,
                              HAVE_BIGENDIAN, &count, &reason))
        return AVERROR_INVALIDDATA;
    s->num_patches = count;
    if (reason == 1) {
        av_log(ac->avctx, AV_LOG_ERROR, "patch construction failed\n");
        return AVERROR_INVALIDDATA;
    }
    if (reason == 2)
        av_log(ac->avctx, AV_LOG_ERROR, "Too many patches: %d\n", (int)count);
    return reason ? -1 : 0;
}
