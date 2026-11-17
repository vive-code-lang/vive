/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_sbr.h>
#include <aac_sbr_bits.h>

static int read_sbr_grid(AACDecContext *ac, SpectralBandReplication *s,
                         GetBitContext *gb, SBRData *d)
{
    const int start = get_bits_count(gb);
    uint64_t end, reason, arg, count, noise, frame, amp, old_time, first, second;
    if (!vive_aac_sbr_grid(SBR_PACKET(gb), d->bs_freq_res, sizeof(d->bs_freq_res),
                           d->t_env, sizeof(d->t_env), d->t_q, sizeof(d->t_q),
                           start, sbr_cursor_limit(gb), s->usac, s->bs_amp_res_header,
                           d->bs_num_env, d->bs_num_noise, d->bs_frame_class,
                           (uint32_t)d->e_a[0], (uint32_t)d->e_a[1],
                           &end, &reason, &arg, &count, &noise, &frame, &amp, &old_time, &first, &second))
        return -1;
    skip_bits_long(gb, (int)(end - start));
    d->bs_num_env = count;
    d->bs_num_noise = noise;
    d->bs_frame_class = frame;
    d->bs_amp_res = amp;
    d->t_env_num_env_old = old_time;
    d->e_a[0] = (int)first;
    d->e_a[1] = (int)second;
    if (reason) {
        static const char *const errors[] = {
            "Invalid bitstream, too many SBR envelopes in FIXFIX type SBR frame: %d\n",
            "Invalid bitstream, too many SBR envelopes in VARVAR type SBR frame: %d\n",
            "Invalid bitstream, bs_pointer points to a middle noise border outside the time borders table: %d\n",
            "Not strictly monotone time borders\n",
        };
        av_log(ac->avctx, AV_LOG_ERROR, errors[reason - 1], (int)arg);
        return -1;
    }
    return 0;
}

static void copy_sbr_grid(SBRData *dst, const SBRData *src)
{
    uint64_t old_time, first;
    vive_aac_sbr_copy_grid(dst->bs_freq_res, sizeof(dst->bs_freq_res),
                           dst->t_env, sizeof(dst->t_env), dst->t_q, sizeof(dst->t_q),
                           src->bs_freq_res, sizeof(src->bs_freq_res),
                           src->t_env, sizeof(src->t_env), src->t_q, sizeof(src->t_q),
                           dst->bs_num_env, (uint32_t)dst->e_a[1], &old_time, &first);
    dst->t_env_num_env_old = old_time;
    dst->e_a[0] = (int)first;
    dst->e_a[1] = src->e_a[1];
    dst->bs_num_env = src->bs_num_env;
    dst->bs_amp_res = src->bs_amp_res;
    dst->bs_num_noise = src->bs_num_noise;
    dst->bs_frame_class = src->bs_frame_class;
}

static void read_sbr_dtdf(SpectralBandReplication *s, GetBitContext *gb, SBRData *d, int independent)
{
    const int start = get_bits_count(gb);
    uint64_t end;
    vive_aac_sbr_deltas(SBR_PACKET(gb), d->bs_df_env, sizeof(d->bs_df_env),
                        d->bs_df_noise, sizeof(d->bs_df_noise), start, sbr_cursor_limit(gb),
                        d->bs_num_env, d->bs_num_noise, s->usac && independent, &end);
    skip_bits_long(gb, (int)(end - start));
}

static void read_sbr_invf(SpectralBandReplication *s, GetBitContext *gb, SBRData *d)
{
    const int start = get_bits_count(gb);
    uint64_t end;
    vive_aac_sbr_inverse(SBR_PACKET(gb), &d->bs_invf_mode[0][0], sizeof(d->bs_invf_mode),
                         start, sbr_cursor_limit(gb), s->n_q, &end);
    skip_bits_long(gb, (int)(end - start));
}

static int sbr_read_levels(AACDecContext *ac, SpectralBandReplication *s, GetBitContext *gb,
                           SBRData *d, int ch, int noise)
{
    const int start = get_bits_count(gb);
    uint64_t end, reason, bad;
    if (!vive_aac_sbr_levels(SBR_PACKET(gb), d->bs_freq_res, sizeof(d->bs_freq_res),
                             noise ? d->bs_df_noise : d->bs_df_env,
                             noise ? sizeof(d->bs_df_noise) : sizeof(d->bs_df_env),
                             noise ? &d->noise_facs_q[0][0] : &d->env_facs_q[0][0],
                             noise ? sizeof(d->noise_facs_q) : sizeof(d->env_facs_q),
                             d->temp_shape, sizeof(d->temp_shape),
                             d->temp_shape_mode, sizeof(d->temp_shape_mode),
                             (uintptr_t)gb, start, sbr_cursor_limit(gb), noise,
                             noise ? d->bs_num_noise : d->bs_num_env, s->n[0], s->n[1], s->n_q,
                             s->bs_coupling, ch, d->bs_amp_res, s->usac && s->inter_tes,
                             &end, &reason, &bad))
        return AVERROR_INVALIDDATA;
    skip_bits_long(gb, (int)(end - start));
    if (reason) {
        av_log(ac->avctx, AV_LOG_ERROR, noise ? "noise_facs_q %d is invalid\n" : "env_facs_q %d is invalid\n",
               (int)bad);
        return AVERROR_INVALIDDATA;
    }
    return 0;
}
static int read_sbr_envelope(AACDecContext *ac, SpectralBandReplication *s, GetBitContext *gb,
                             SBRData *d, int ch)
{
    return sbr_read_levels(ac, s, gb, d, ch, 0);
}
static int read_sbr_noise(AACDecContext *ac, SpectralBandReplication *s, GetBitContext *gb,
                          SBRData *d, int ch)
{
    return sbr_read_levels(ac, s, gb, d, ch, 1);
}
