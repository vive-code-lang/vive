/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Adapted from FFmpeg's aacdec_usac.c, copyright (c) 2024 Lynne <dev@lynne.ee>.
 */
#include <vive_usac_reconstruction.h>

#define USAC_RECON_IN(a) (const uint8_t *)(a), sizeof(a)
#define USAC_RECON_OUT(a) (uint8_t *)(a), sizeof(a)
#define USAC_RECON_LAYOUT(ics) (const uint8_t *)(ics)->swb_offset, \
    ((ics)->num_swb + 1) * sizeof(*(ics)->swb_offset), USAC_RECON_IN((ics)->group_len)

static void apply_noise_fill(AACDecContext *ac, SingleChannelElement *sce, AACUsacElemData *ue)
{
    IndividualChannelStream *ics = &sce->ics;
    uint64_t next;
    if (vive_usac_recon_noise(USAC_RECON_LAYOUT(ics), USAC_RECON_OUT(sce->coeffs),
                              USAC_RECON_OUT(sce->sfo), ics->num_window_groups, ics->max_sfb,
                              ac->oc[1].m4ac.frame_length_short,
                              ics->window_sequence[0] == EIGHT_SHORT_SEQUENCE,
                              ue->noise.level, ue->noise.offset, sce->ue.noise.seed,
                              HAVE_BIGENDIAN, &next))
        sce->ue.noise.seed = next;
}

static void spectrum_scale(AACDecContext *ac, SingleChannelElement *sce, AACUsacElemData *ue)
{
    IndividualChannelStream *ics = &sce->ics;
    apply_noise_fill(ac, sce, ue);
    ac->dsp.dequant_scalefactors(sce);
    vive_usac_recon_scale(USAC_RECON_LAYOUT(ics), USAC_RECON_IN(sce->sf),
                          USAC_RECON_OUT(sce->coeffs), ics->num_window_groups,
                          ics->max_sfb, HAVE_BIGENDIAN);
}

static void usac_recon_downmix(ChannelElement *cpe, float *mix, int previous)
{
    IndividualChannelStream *ics = &cpe->ch[0].ics;
    vive_usac_recon_downmix(USAC_RECON_LAYOUT(ics), USAC_RECON_IN(cpe->us.pred_used),
                            USAC_RECON_IN(cpe->ch[0].coeffs), USAC_RECON_IN(cpe->ch[1].coeffs),
                            (uint8_t *)mix, sizeof(cpe->us.dmix_re), ics->num_window_groups,
                            cpe->max_sfb_ste, previous, cpe->us.pred_dir, HAVE_BIGENDIAN);
}

static const float *complex_stereo_get_filter(ChannelElement *cpe, int previous)
{
    IndividualChannelStream *ics = &cpe->ch[0].ics;
    uint64_t row, shape;
    if (!vive_usac_recon_filter(ics->window_sequence[0], ics->use_kb_window[0],
                                ics->use_kb_window[1], previous, &row, &shape))
        return NULL;
    return ff_aac_usac_mdst_filt_cur[row][shape];
}

static void complex_stereo_interpolate_imag(float *im, float *re, const float f[7],
                                            int len, int even, int odd)
{
    vive_usac_recon_imag((const uint8_t *)re, len * sizeof(*re), (const uint8_t *)f,
                         7 * sizeof(*f), (uint8_t *)im, len * sizeof(*im), len,
                         even < 0, odd < 0, HAVE_BIGENDIAN);
}

static void apply_complex_stereo(AACDecContext *ac, ChannelElement *cpe)
{
    IndividualChannelStream *ics = &cpe->ch[0].ics;
    AACUsacStereo *us = &cpe->us;
    vive_usac_recon_stereo(USAC_RECON_LAYOUT(ics), USAC_RECON_IN(us->pred_used),
                           USAC_RECON_IN(us->alpha_q_re), USAC_RECON_IN(us->alpha_q_im),
                           USAC_RECON_IN(us->dmix_im), USAC_RECON_OUT(cpe->ch[0].coeffs),
                           USAC_RECON_OUT(cpe->ch[1].coeffs), ics->num_window_groups,
                           cpe->max_sfb_ste, us->pred_dir, HAVE_BIGENDIAN);
}

static void spectrum_decode(AACDecContext *ac, AACUSACConfig *config, ChannelElement *cpe, int channels)
{
    AACUsacStereo *us = &cpe->us;
    unsigned tns = 0, core = 0;
    uint8_t ops[12];
    uint64_t count;
    for (int ch = 0; ch < channels; ch++) {
        tns |= !!cpe->ch[ch].tns.present << ch;
        core |= !!cpe->ch[ch].ue.core_mode << ch;
    }
    if (!vive_usac_recon_plan(ops, sizeof(ops), channels, us->common_window,
                              us->ms_mask_mode, us->use_prev_frame, us->tns_on_lr, tns, core,
                              ac->oc[1].m4ac.frame_length_short, &count))
        return;
    for (unsigned i = 0; i < count; i++) {
        unsigned op = ops[i];
        switch (op) {
        case 0: case 1:
            spectrum_scale(ac, &cpe->ch[op], &cpe->ch[op].ue);
            break;
        case 2: case 3: {
            SingleChannelElement *sce = &cpe->ch[op - 2];
            ac->dsp.apply_tns(sce->coeffs, &sce->tns, &sce->ics, 1);
            break;
        }
        case 4: apply_complex_stereo(ac, cpe); break;
        case 5: ac->dsp.apply_mid_side_stereo(ac, cpe); break;
        case 6:
            for (int ch = 0; ch < channels; ch++)
                memcpy(cpe->ch[ch].prev_coeffs, cpe->ch[ch].coeffs, sizeof(cpe->ch[ch].coeffs));
            memcpy(us->prev_alpha_q_re, us->alpha_q_re, sizeof(us->alpha_q_re));
            memcpy(us->prev_alpha_q_im, us->alpha_q_im, sizeof(us->alpha_q_im));
            break;
        case 7: case 8: ac->dsp.imdct_and_windowing(ac, &cpe->ch[op - 7]); break;
        case 9: case 10: ac->dsp.imdct_and_windowing_768(ac, &cpe->ch[op - 9]); break;
        case 11: usac_recon_downmix(cpe, us->dmix_re, 0); break;
        case 12: usac_recon_downmix(cpe, us->prev_dmix_re, 1); break;
        case 13:
            complex_stereo_interpolate_imag(us->dmix_im, us->dmix_re,
                                            complex_stereo_get_filter(cpe, 0),
                                            config->core_frame_len, 1, 1);
            break;
        case 14:
            complex_stereo_interpolate_imag(us->dmix_im, us->prev_dmix_re,
                                            complex_stereo_get_filter(cpe, 1),
                                            config->core_frame_len, -1, 1);
            break;
        }
    }
}
#undef USAC_RECON_IN
#undef USAC_RECON_OUT
#undef USAC_RECON_LAYOUT
