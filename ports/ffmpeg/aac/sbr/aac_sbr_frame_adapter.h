/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_sbr.h>
#if USE_FIXED
#define SBR(name) ff_vive_sbr_fixed_##name
#define SBR_EXTENSION vive_aac_sbr_extension_fixed
#else
#define SBR(name) ff_vive_sbr_float_##name
#define SBR_EXTENSION vive_aac_sbr_extension_float
#endif

typedef struct FFViveSBRFrame {
    AACDecContext *ac;
    SpectralBandReplication *s;
    GetBitContext *gb, *host;
#if !USE_FIXED
    AACUsacElemConfig *ue;
#endif
} FFViveSBRFrame;

static inline FFViveSBRFrame *sbr_frame(uint64_t handle)
{
    return (FFViveSBRFrame *)(uintptr_t)handle;
}

/* Define a strongly typed private host operation for this FFmpeg ABI. The
 * checked program specializes on the arithmetic profile at compile time. */
#define SBR_SERVICE(name, ...) \
    bool SBR(name)(uint64_t handle, __VA_ARGS__); \
    bool SBR(name)(uint64_t handle, __VA_ARGS__)
#define SBR_ACTION(name) \
    bool SBR(name)(uint64_t handle); \
    bool SBR(name)(uint64_t handle)

SBR_SERVICE(bits, uint64_t width, uint64_t *value)
{
    GetBitContext *gb = sbr_frame(handle)->gb;
    *value = width == 1 ? get_bits1(gb) : get_bits(gb, width);
    return true;
}
SBR_SERVICE(peek, uint64_t width, uint64_t *value)
{
    *value = show_bits(sbr_frame(handle)->gb, width);
    return true;
}
SBR_SERVICE(skip, uint64_t width) { skip_bits_long(sbr_frame(handle)->gb, width); return true; }
SBR_SERVICE(advance_host, uint64_t width) { skip_bits_long(sbr_frame(handle)->host, width); return true; }
SBR_SERVICE(position, uint64_t *value) { *value = get_bits_count(sbr_frame(handle)->gb); return true; }
SBR_SERVICE(active, uint64_t *value) { *value = sbr_frame(handle)->s->start; return true; }
SBR_SERVICE(reset_flag, uint64_t *value) { *value = sbr_frame(handle)->s->reset; return true; }
SBR_SERVICE(ps_allowed, uint64_t *value) { *value = sbr_frame(handle)->ac->oc[1].m4ac.ps; return true; }
SBR_SERVICE(tag, uint64_t value) { sbr_frame(handle)->s->id_aac = value; return true; }
SBR_SERVICE(set_ready, uint64_t value) { sbr_frame(handle)->s->ready_for_dequant = value; return true; }
SBR_SERVICE(coupling, uint64_t value) { sbr_frame(handle)->s->bs_coupling = value; return true; }
SBR_SERVICE(set_reset, uint64_t value) { sbr_frame(handle)->s->reset = value; return true; }

SBR_SERVICE(rates, uint64_t *base, uint64_t *internal, uint64_t *extension)
{
    const FFViveSBRFrame *f = sbr_frame(handle);
    *base = f->ac->oc[1].m4ac.sample_rate;
    *internal = f->s->sample_rate;
    *extension = f->ac->oc[1].m4ac.ext_sample_rate;
    return true;
}
SBR_SERVICE(set_rates, uint64_t internal, uint64_t extension)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    f->s->sample_rate = internal;
    f->ac->oc[1].m4ac.ext_sample_rate = extension;
    return true;
}
SBR_ACTION(push_geometry)
{
    SpectralBandReplication *s = sbr_frame(handle)->s;
    s->kx[0] = s->kx[1];
    s->m[0] = s->m[1];
    s->kx_and_m_pushed = 1;
    return true;
}
SBR_ACTION(turnoff) { sbr_turnoff(sbr_frame(handle)->s); return true; }
SBR_SERVICE(header, uint64_t usac, uint64_t *count)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    *count = read_sbr_header(f->s, f->gb, usac);
    return true;
}
SBR_ACTION(master)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    return sbr_make_f_master(f->ac, f->s, &f->s->spectrum_params) >= 0;
}
SBR_ACTION(derived)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    return sbr_derive_bands(f->ac, f->s) >= 0;
}
SBR_ACTION(patches)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    return sbr_hf_calc_npatches(f->ac, f->s) >= 0;
}
SBR_ACTION(limiter)
{
    sbr_make_f_tablelim(sbr_frame(handle)->s);
    return true;
}
SBR_ACTION(reset_noise_indices)
{
    SBRData *d = sbr_frame(handle)->s->data;
    d[0].f_indexnoise = 0;
    d[1].f_indexnoise = 0;
    return true;
}
SBR_SERVICE(grid, uint64_t ch)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    return !read_sbr_grid(f->ac, f->s, f->gb, &f->s->data[ch]);
}
SBR_ACTION(copy_grid)
{
    SBRData *d = sbr_frame(handle)->s->data;
    copy_sbr_grid(&d[1], &d[0]);
    return true;
}
SBR_SERVICE(deltas, uint64_t ch, uint64_t independent)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    read_sbr_dtdf(f->s, f->gb, &f->s->data[ch], independent);
    return true;
}
SBR_SERVICE(inverse, uint64_t ch)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    read_sbr_invf(f->s, f->gb, &f->s->data[ch]);
    return true;
}
SBR_ACTION(copy_inverse)
{
    SBRData *d = sbr_frame(handle)->s->data;
    memcpy(d[1].bs_invf_mode[1], d[1].bs_invf_mode[0], sizeof(d[1].bs_invf_mode[0]));
    memcpy(d[1].bs_invf_mode[0], d[0].bs_invf_mode[0], sizeof(d[1].bs_invf_mode[0]));
    return true;
}
SBR_SERVICE(envelope, uint64_t ch, uint64_t *status)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    *status = (int64_t)read_sbr_envelope(f->ac, f->s, f->gb, &f->s->data[ch], ch);
    return true;
}
SBR_SERVICE(noise, uint64_t ch, uint64_t *status)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    *status = (int64_t)read_sbr_noise(f->ac, f->s, f->gb, &f->s->data[ch], ch);
    return true;
}
SBR_SERVICE(sinusoid_flag, uint64_t ch, uint64_t flag, uint64_t *bands)
{
    SpectralBandReplication *s = sbr_frame(handle)->s;
    s->data[ch].bs_add_harmonic_flag = flag;
    *bands = s->n[1];
    return true;
}
SBR_SERVICE(sinusoid, uint64_t ch, uint64_t band, uint64_t value)
{
    sbr_frame(handle)->s->data[ch].bs_add_harmonic[band] = value;
    return true;
}
SBR_SERVICE(ps, uint64_t left, uint64_t *used)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    *used = ff_ps_read_data(f->ac->avctx, f->gb, &f->s->ps.common, left);
    return true;
}
SBR_ACTION(mark_ps)
{
    AACDecContext *ac = sbr_frame(handle)->ac;
    ac->avctx->profile = AV_PROFILE_AAC_HE_V2;
    ac->warned_he_aac_mono = 1;
    return true;
}
SBR_SERVICE(diagnostic, uint64_t code, uint64_t a, uint64_t b)
{
    AVCodecContext *av = sbr_frame(handle)->ac->avctx;
    switch (code) {
    case 0: av_log(av, AV_LOG_ERROR, "SBR reset failed. Switching SBR to pure upsampling mode.\n"); break;
    case 1: av_log(av, AV_LOG_ERROR, "Parametric Stereo signaled to be not-present but was found in the bitstream.\n"); break;
    case 2: avpriv_request_sample(av, "Reserved SBR extensions"); break;
    case 3: av_log(av, AV_LOG_ERROR, "SBR Extension over read.\n"); break;
    case 4: av_log(av, AV_LOG_ERROR, "Invalid bitstream - cannot apply SBR to element type %d\n", (int)a); break;
    case 5: av_log(av, AV_LOG_ERROR, "Expected to read %d SBR bytes actually read %d.\n", (int)a, (int)b); break;
    }
    return true;
}

int AAC_RENAME(ff_aac_sbr_decode_extension)(AACDecContext *ac, ChannelElement *che,
                                            GetBitContext *gb, int crc, int cnt, int id)
{
    GetBitContext local = *gb;
    FFViveSBRFrame f = { .ac = ac, .s = get_sbr(che), .gb = &local, .host = gb };
    uint64_t used;
    SBR_EXTENSION((uintptr_t)&f, crc, cnt, id, &used);
    return (int)used;
}
#if !USE_FIXED
bool ff_vive_sbr_usac_begin(uint64_t, uint64_t);
bool ff_vive_sbr_usac_info(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sbr_default_header(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sbr_update_limiter(uint64_t);
bool ff_vive_sbr_usac_start(uint64_t);

bool ff_vive_sbr_usac_begin(uint64_t handle, uint64_t id)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    f->s->reset = 0;
    f->s->usac = 1;
    f->s->sample_rate = f->ac->oc[1].m4ac.ext_sample_rate;
    f->s->id_aac = id;
    return true;
}
bool ff_vive_sbr_usac_info(uint64_t handle, uint64_t resolution, uint64_t crossover, uint64_t preprocess)
{
    SpectralBandReplication *s = sbr_frame(handle)->s;
    s->bs_amp_res_header = resolution;
    s->spectrum_params.bs_xover_band = crossover;
    s->bs_sbr_preprocessing = preprocess;
    return true;
}
bool ff_vive_sbr_default_header(uint64_t handle, uint64_t *spectrum_changed, uint64_t *limiter_changed)
{
    FFViveSBRFrame *f = sbr_frame(handle);
    SpectralBandReplication *s = f->s;
    const AACUsacElemConfig *ue = f->ue;
    SpectrumParameters old = s->spectrum_params;
    unsigned old_limiter = s->bs_limiter_bands;
    s->inter_tes = ue->sbr.bs_intertes;
    s->spectrum_params.bs_start_freq = ue->sbr.dflt.start_freq;
    s->spectrum_params.bs_stop_freq = ue->sbr.dflt.stop_freq;
    s->spectrum_params.bs_freq_scale = ue->sbr.dflt.freq_scale;
    s->spectrum_params.bs_alter_scale = ue->sbr.dflt.alter_scale;
    s->spectrum_params.bs_noise_bands = ue->sbr.dflt.noise_bands;
    s->bs_limiter_bands = ue->sbr.dflt.limiter_bands;
    s->bs_limiter_gains = ue->sbr.dflt.limiter_gains;
    s->bs_interpol_freq = ue->sbr.dflt.interpol_freq;
    s->bs_smoothing_mode = ue->sbr.dflt.smoothing_mode;
    *spectrum_changed = memcmp(&old, &s->spectrum_params, sizeof(old)) != 0;
    *limiter_changed = old_limiter != s->bs_limiter_bands;
    return true;
}
bool ff_vive_sbr_update_limiter(uint64_t handle) { sbr_make_f_tablelim(sbr_frame(handle)->s); return true; }
bool ff_vive_sbr_usac_start(uint64_t handle) { sbr_frame(handle)->s->start = 1; return true; }

int ff_aac_sbr_config_usac(AACDecContext *ac, ChannelElement *che, AACUsacElemConfig *ue)
{
    sbr_turnoff(get_sbr(che));
    return 0;
}
int ff_aac_sbr_decode_usac_data(AACDecContext *ac, ChannelElement *che, AACUsacElemConfig *ue,
                                GetBitContext *gb, int channels, int independent)
{
    FFViveSBRFrame f = { .ac = ac, .s = get_sbr(che), .gb = gb, .ue = ue };
    uint64_t result;
    vive_aac_sbr_usac((uintptr_t)&f, channels, independent, &result);
    return (int)result;
}
#endif
#undef SBR_ACTION
#undef SBR_SERVICE
#undef SBR_EXTENSION
#undef SBR
