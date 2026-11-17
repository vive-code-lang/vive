/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include USAC_ORACLE_SOURCE

static const uint16_t short_offsets[] = {0,4,8,12,16,20,32,48,64,96,128};
static const uint16_t long_offsets[] = {0,16,64,112,120,144,160,192,256,512,768,1024};
static ChannelElement *current;
static unsigned trace[12], trace_len;
static uint32_t state;

static uint32_t random_bits(void)
{
    state = state * 1664525u + 1013904223u;
    return state;
}

static float random_sample(void)
{
    uint32_t bits = random_bits();
    uint32_t ie = (bits & 0x807fffff) | ((118 + ((bits >> 23) & 15)) << 23);
    return av_int2float(ie);
}

static void dequant(SingleChannelElement *sce)
{
    trace[trace_len++] = sce == &current->ch[1];
    for (int b = 0; b < 128; b++)
        sce->sf[b] = 1.f + ((sce->sfo[b]+233) & 63) * 0.03125f;
}

static void tns(void *coeff, TemporalNoiseShaping *unused, IndividualChannelStream *ics, int decode)
{
    trace[trace_len++] = 2 + (ics == &current->ch[1].ics);
    ((float *)coeff)[0] = ((float *)coeff)[0] + 3.75f;
}

static void mid_side(AACDecContext *ac, ChannelElement *cpe)
{
    trace[trace_len++] = 4;
    cpe->ch[0].coeffs[0] += cpe->ch[1].coeffs[0];
}

static void transform(AACDecContext *ac, SingleChannelElement *sce)
{
    trace[trace_len++] = 5 + (sce == &current->ch[1]);
    sce->coeffs[1] += 1.125f;
}

static void transform768(AACDecContext *ac, SingleChannelElement *sce)
{
    trace[trace_len++] = 7 + (sce == &current->ch[1]);
    sce->coeffs[1] += 2.25f;
}

static int dump(const char *label, unsigned trial, const void *p, size_t bytes)
{
    if (!strcmp(label,"trace")) {
        fwrite(&trial,1,sizeof(trial),stdout);
        fwrite(&trace_len,1,sizeof(trace_len),stdout);
    }
    return fwrite(p,1,bytes,stdout) == bytes;
}

static void make_case(AACDecContext *ac, ChannelElement *cpe, unsigned trial, int seq)
{
    state = 0x173e1207u + trial;
    int short_frame = (trial >> 2) & 1, short_window = seq == EIGHT_SHORT_SEQUENCE;
    ac->oc[1].m4ac.frame_length_short = short_frame;
    cpe->us.common_window = !(trial % 9 == 0);
    cpe->us.pred_dir = trial & 1;
    cpe->us.ms_mask_mode = trial % 6 < 4 ? 3 : trial % 3;
    cpe->us.use_prev_frame = (trial >> 1) & 1;
    cpe->us.tns_on_lr = (trial >> 3) & 1;
    const uint16_t *offsets = short_window ? short_offsets : long_offsets;
    int bands = short_window ? 10 : 11-short_frame;
    int groups = short_window ? 3 : 1;
    cpe->max_sfb_ste = bands - (trial % 5 == 0);
    for (int ch = 0; ch < 2; ch++) {
        SingleChannelElement *sce = &cpe->ch[ch];
        IndividualChannelStream *ics = &sce->ics;
        ics->window_sequence[0] = seq;
        ics->use_kb_window[0] = (trial >> 1) & 1;
        ics->use_kb_window[1] = (trial >> 3) & 1;
        ics->num_swb = bands;
        ics->max_sfb = bands - (trial % 4 == 1);
        ics->swb_offset = offsets;
        ics->num_window_groups = groups;
        ics->group_len[0] = short_window ? 2 : 1;
        ics->group_len[1] = 5;
        ics->group_len[2] = 1;
        sce->ue.noise.level = (trial+ch) & 7;
        sce->ue.noise.offset = (trial*7 + ch*3) & 31;
        sce->ue.noise.seed = random_bits();
        sce->ue.core_mode = (trial + ch) % 11 == 0;
        sce->tns.present = (trial >> ch) & 1;
        for (int i=0;i<1024;i++) {
            sce->coeffs[i] = ((i / 16 + ch + trial) % 3 == 0 || i % 13 == 0)
                            ? av_int2float((uint32_t)(i & 1) << 31) : random_sample();
            sce->prev_coeffs[i] = random_sample();
            if (ch) {
                cpe->us.dmix_im[i] = random_sample();
                cpe->us.dmix_re[i] = random_sample();
                cpe->us.prev_dmix_re[i] = random_sample();
                cpe->us.alpha_q_re[i] = random_sample();
                cpe->us.alpha_q_im[i] = random_sample();
            }
        }
        for (int i=0;i<128;i++) {
            sce->sfo[i] = (i % 5) ? -150 + (int)(random_bits()%161) : -200;
            cpe->us.pred_used[i] = (i+trial)%3 != 0;
        }
    }
}

int main(void)
{
    AACDecContext *ac = av_mallocz(sizeof(*ac));
    ChannelElement *cpe = av_mallocz(sizeof(*cpe));
    AACUSACConfig config = {0};
    if (!ac || !cpe || !(ac->fdsp = avpriv_float_dsp_alloc(0))) return 1;
    current = cpe;
    ac->dsp.dequant_scalefactors = dequant;
    ac->dsp.apply_tns = tns;
    ac->dsp.apply_mid_side_stereo = mid_side;
    ac->dsp.imdct_and_windowing = transform;
    ac->dsp.imdct_and_windowing_768 = transform768;
    for (unsigned t=0;t<96;t++) {
        memset(cpe,0,sizeof(*cpe));
        make_case(ac,cpe,t,(t / 4 + t) & 3);
        int len = config.core_frame_len = ac->oc[1].m4ac.frame_length_short ? 768 : 1024;
        float im[1024];
        memcpy(im,cpe->us.dmix_im,sizeof(im));
        for (int previous=0;previous<2;previous++) {
            const float *filter = complex_stereo_get_filter(cpe,previous);
            dump("filter",t,filter,7*sizeof(*filter));
            complex_stereo_interpolate_imag(im,cpe->us.dmix_re,filter,len,previous ? -1 : 1,(t&1) ? -1 : 1);
            dump("interpolate",t,im,sizeof(im));
        }
        trace_len=0;
        spectrum_decode(ac,&config,cpe,t%7 ? 2:1);
        dump("trace",t,trace,trace_len*sizeof(*trace));
        for (int ch=0;ch<2;ch++) {
            SingleChannelElement *s=&cpe->ch[ch];
            dump("coeff",t,s->coeffs,sizeof(s->coeffs));
            dump("previous",t,s->prev_coeffs,sizeof(s->prev_coeffs));
            dump("seed",t,&s->ue.noise.seed,sizeof(s->ue.noise.seed));
            dump("sfo",t,s->sfo,sizeof(s->sfo));
        }
        dump("mix",t,cpe->us.dmix_re,sizeof(cpe->us.dmix_re));
        dump("prior mix",t,cpe->us.prev_dmix_re,sizeof(cpe->us.prev_dmix_re));
        dump("imag",t,cpe->us.dmix_im,sizeof(cpe->us.dmix_im));
        dump("alpha",t,cpe->us.prev_alpha_q_re,sizeof(cpe->us.prev_alpha_q_re));
        dump("alpha",t,cpe->us.prev_alpha_q_im,sizeof(cpe->us.prev_alpha_q_im));
    }
    av_free(ac->fdsp);
    av_free(ac);
    av_free(cpe);
    return ferror(stdout) != 0;
}
