/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <mysofa.h>
#include "libavutil/intfloat.h"
#include "sofalizer.h"
#define VIVE_HEADPHONE_TIME_DISPATCH
#include "headphone_time.h"

typedef struct SofaSetup {
    AVFilterContext *ctx;
    float *raw[2];
    float coordinates[3];
} SofaSetup;

static AVFilterContext *sofa_ctx(uint64_t ptr) { return (AVFilterContext *)(uintptr_t)ptr; }
static SofaSetup *sofa_job(uint64_t ptr) { return (SofaSetup *)(uintptr_t)ptr; }

bool vso_open(uint64_t host, uint64_t *status)
{
    AVFilterContext *ctx = sofa_ctx(host);
    SOFAlizerContext *s = ctx->priv;
    int why = 0;
    s->sofa.hrtf = mysofa_load(s->filename, &why);
    *status = 0;
    if (why || !s->sofa.hrtf) {
        av_log(ctx, AV_LOG_ERROR, "Can't find SOFA-file '%s'\n", s->filename);
        *status = AVERROR(EINVAL);
    }
    return true;
}

bool vso_check(uint64_t host, uint64_t *status)
{
    AVFilterContext *ctx = sofa_ctx(host);
    SOFAlizerContext *s = ctx->priv;
    *status = mysofa_check(s->sofa.hrtf);
    if (*status)
        av_log(ctx, AV_LOG_ERROR, "Selected SOFA file is invalid. Please select valid SOFA file.\n");
    return true;
}

bool vso_normalize(uint64_t host)
{
    SOFAlizerContext *s = sofa_ctx(host)->priv;
    mysofa_loudness(s->sofa.hrtf);
    return true;
}

bool vso_minimum_phase(uint64_t host)
{
    SOFAlizerContext *s = sofa_ctx(host)->priv;
    mysofa_minphase(s->sofa.hrtf, 0.01f);
    return true;
}

bool vso_cartesian(uint64_t host)
{
    SOFAlizerContext *s = sofa_ctx(host)->priv;
    mysofa_tocartesian(s->sofa.hrtf);
    return true;
}

bool vso_lookup_init(uint64_t host)
{
    SOFAlizerContext *s = sofa_ctx(host)->priv;
    s->sofa.lookup = mysofa_lookup_init(s->sofa.hrtf);
    return s->sofa.lookup != NULL;
}

bool vso_neighbors(uint64_t host)
{
    SOFAlizerContext *s = sofa_ctx(host)->priv;
    s->sofa.neighborhood = mysofa_neighborhood_init_withstepdefine(s->sofa.hrtf, s->sofa.lookup,
                                                                   s->anglestep, s->radstep);
    return true;
}

bool vso_fir(uint64_t host)
{
    SOFAlizerContext *s = sofa_ctx(host)->priv;
    s->sofa.fir = av_calloc((size_t)s->sofa.hrtf->N * s->sofa.hrtf->R, sizeof(float));
    return s->sofa.fir != NULL;
}

bool vso_rate(uint64_t host, uint64_t *valid)
{
    AVFilterContext *ctx = sofa_ctx(host);
    SOFAlizerContext *s = ctx->priv;
    *valid = s->sofa.hrtf->DataSamplingRate.elements == 1;
    if (*valid) {
        char *license = mysofa_getAttribute(s->sofa.hrtf->attributes, (char *)"License");
        s->sample_rate = s->sofa.hrtf->DataSamplingRate.values[0];
        av_log(ctx, AV_LOG_DEBUG, "Original IR length: %d.\n", s->sofa.hrtf->N);
        if (license)
            av_log(ctx, AV_LOG_INFO, "SOFA license: %s\n", license);
    }
    return true;
}

bool vso_report(uint64_t host, uint64_t event)
{
    AVFilterContext *ctx = sofa_ctx(host);
    SOFAlizerContext *s = ctx->priv;
    if (event == 0)
        av_log(ctx, AV_LOG_ERROR, "Valid SOFA filename must be set.\n");
    else if (event == 1)
        av_log(ctx, AV_LOG_DEBUG, "File '%s' loaded.\n", s->filename);
    else {
        av_log(ctx, AV_LOG_ERROR, "Error while loading SOFA file: '%s'\n", s->filename);
        av_log(ctx, AV_LOG_ERROR, "No valid SOFA file could be loaded. Please specify valid SOFA file.\n");
    }
    return true;
}

bool vso_expf(uint64_t bits, uint64_t *result)
{
    *result = av_float2int(expf(av_int2float(bits)));
    return true;
}

bool vso_begin(uint64_t raw, uint64_t channels, uint64_t length, uint64_t padded,
               uint64_t frames, uint64_t lfe_gain)
{
    SofaSetup *job = sofa_job(raw);
    SOFAlizerContext *s = job->ctx->priv;
    s->n_conv = channels;
    s->sofa.ir_samples = length;
    s->sofa.n_samples = padded;
    s->nb_samples = frames;
    s->gain_lfe = av_int2float(lfe_gain);
    s->lfe_channel = -1;
    s->time_mode = vhp_time_mode();
    for (int ear = 0; ear < 2; ear++) {
        s->delay[ear] = av_calloc(channels, sizeof(int));
        job->raw[ear] = av_calloc((size_t)channels * padded, sizeof(float));
        if (!s->delay[ear] || !job->raw[ear])
            return false;
        if (s->type == TIME_DOMAIN) {
            s->data_ir[ear] = av_calloc((size_t)channels * padded, sizeof(float));
            s->temp_src[ear] = av_calloc(padded + vhp_time_extra(s->time_mode, padded), sizeof(float));
            if (!s->data_ir[ear] || !s->temp_src[ear])
                return false;
        }
    }
    return true;
}

bool vso_speaker_fields(uint64_t raw, const uint8_t *text, size_t size, uint64_t *id,
                        uint64_t *azim, uint64_t *elev, uint64_t *fields)
{
    AVFilterContext *ctx = sofa_job(raw)->ctx;
    enum AVChannel channel;
    char name[8] = { 0 };
    int len;
    float az = 0, el = 0;
    *id = *azim = *elev = *fields = 0;
    if (av_sscanf((const char *)text, "%7[A-Z]%n", name, &len)) {
        channel = av_channel_from_string(name);
        if (channel < 0 || channel >= 64) {
            av_log(ctx, AV_LOG_WARNING, "Failed to parse '%s' as channel name.\n", name);
            return true;
        }
    } else {
        int index;
        if (av_sscanf((const char *)text, "%d%n", &index, &len) != 1)
            return true;
        if (index < 0 || index >= 64) {
            av_log(ctx, AV_LOG_WARNING, "Failed to parse '%d' as channel number.\n", index);
            return true;
        }
        channel = index;
    }
    if (av_sscanf((const char *)text + len, "%f %f", &az, &el) > 0) {
        *id = channel;
        *azim = av_float2int(az);
        *elev = av_float2int(el);
        *fields = 1;
    }
    return true;
}

bool vso_set_speaker(uint64_t raw, uint64_t id, uint64_t az, uint64_t el)
{
    SOFAlizerContext *s = sofa_job(raw)->ctx->priv;
    s->vspkrpos[id] = (VirtualSpeaker){ 1, av_int2float(az), av_int2float(el) };
    return true;
}

bool vso_parse_layout(uint64_t raw)
{
    SOFAlizerContext *s = sofa_job(raw)->ctx->priv;
    char *copy = av_strdup(s->speakers_pos);
    bool ok = !copy || vive_sofalizer_overrides((uint8_t *)copy, strlen(copy) + 1, raw);
    av_free(copy);
    return ok;
}

bool vso_channel(uint64_t raw, uint64_t ch, uint64_t *id, uint64_t *set,
                 uint64_t *az, uint64_t *el)
{
    AVFilterContext *ctx = sofa_job(raw)->ctx;
    SOFAlizerContext *s = ctx->priv;
    const VirtualSpeaker *speaker = &s->vspkrpos[ch];
    *id = av_channel_layout_channel_from_index(&ctx->inputs[0]->ch_layout, ch);
    *set = speaker->set;
    *az = av_float2int(speaker->azim);
    *el = av_float2int(speaker->elev);
    return true;
}

bool vso_locate(uint64_t raw, uint64_t ch, uint64_t az, uint64_t el, uint64_t lfe,
                uint64_t *point)
{
    SofaSetup *job = sofa_job(raw);
    SOFAlizerContext *s = job->ctx->priv;
    if (lfe)
        s->lfe_channel = ch;
    job->coordinates[0] = av_int2float(az);
    job->coordinates[1] = av_int2float(el);
    job->coordinates[2] = s->radius;
    mysofa_s2c(job->coordinates);
    *point = mysofa_lookup(s->sofa.lookup, job->coordinates);
    return true;
}

bool vso_interpolated(uint64_t raw, uint64_t ch, uint64_t point, uint64_t *left, uint64_t *right)
{
    SofaSetup *job = sofa_job(raw);
    SOFAlizerContext *s = job->ctx->priv;
    float delays[2];
    int *neighbors = mysofa_neighborhood(s->sofa.neighborhood, point);
    const float *res = mysofa_interpolate(s->sofa.hrtf, job->coordinates, point, neighbors,
                                          s->sofa.fir, delays);
    size_t n = s->sofa.ir_samples, offset = ch * s->sofa.n_samples;
    for (int ear = 0; ear < 2; ear++)
        memcpy(job->raw[ear] + offset, res + ear * n, n * sizeof(float));
    *left = av_float2int(delays[0]);
    *right = av_float2int(delays[1]);
    return true;
}

bool vso_measured(uint64_t raw, uint64_t ch, uint64_t point, uint64_t *left, uint64_t *right)
{
    SofaSetup *job = sofa_job(raw);
    SOFAlizerContext *s = job->ctx->priv;
    struct MYSOFA_HRTF *h = s->sofa.hrtf;
    size_t length = h->N * sizeof(float), start = ch * s->sofa.n_samples;
    return vive_sofalizer_measurement((const uint8_t *)h->DataIR.values,
                    (size_t)h->DataIR.elements * sizeof(float), (const uint8_t *)h->DataDelay.values,
                    (size_t)h->DataDelay.elements * sizeof(float), (uint8_t *)(job->raw[0] + start), length,
                    (uint8_t *)(job->raw[1] + start), length, point, h->R, h->N, h->DataDelay.elements,
                    HAVE_BIGENDIAN, left, right);
}

bool vso_record_delay(uint64_t raw, uint64_t ch, uint64_t left, uint64_t right)
{
    SOFAlizerContext *s = sofa_job(raw)->ctx->priv;
    s->delay[0][ch] = (int)left;
    s->delay[1][ch] = (int)right;
    return true;
}

bool vso_storage(uint64_t raw, uint64_t capacity, uint64_t fft, uint64_t max_delay, uint64_t *status)
{
    SofaSetup *job = sofa_job(raw);
    SOFAlizerContext *s = job->ctx->priv;
    s->buffer_length = capacity;
    s->n_fft = fft;
    s->sofa.max_delay = max_delay;
    *status = 0;
    const float scale = 1;
    for (int ear = 0; ear < 2; ear++) {
        size_t channels = s->type == TIME_DOMAIN ? s->n_conv : 1;
        s->ringbuffer[ear] = av_calloc(capacity * channels, sizeof(float));
        if (!s->ringbuffer[ear])
            goto nomem;
        if (s->type == TIME_DOMAIN)
            continue;
        av_tx_uninit(&s->fft[ear]);
        av_tx_uninit(&s->ifft[ear]);
        int ret = av_tx_init(&s->fft[ear], &s->tx_fn[ear], AV_TX_FLOAT_FFT, 0, fft, &scale, 0);
        if (ret >= 0)
            ret = av_tx_init(&s->ifft[ear], &s->itx_fn[ear], AV_TX_FLOAT_FFT, 1, fft, &scale, 0);
        if (ret < 0) {
            *status = ret;
            return true;
        }
        s->in_fft[ear] = av_malloc_array(fft, sizeof(AVComplexFloat));
        s->out_fft[ear] = av_malloc_array(fft, sizeof(AVComplexFloat));
        s->temp_afft[ear] = av_malloc_array(fft, sizeof(AVComplexFloat));
        s->data_hrtf[ear] = av_malloc_array(fft * s->n_conv, sizeof(AVComplexFloat));
        if (!s->in_fft[ear] || !s->out_fft[ear] || !s->temp_afft[ear] || !s->data_hrtf[ear])
            goto nomem;
    }
    return true;
nomem:
    *status = AVERROR(ENOMEM);
    return true;
}

bool vso_response(uint64_t raw, uint64_t ch, uint64_t ear, uint64_t frequency, uint64_t gain)
{
    SofaSetup *job = sofa_job(raw);
    SOFAlizerContext *s = job->ctx->priv;
    size_t start = ch * s->sofa.n_samples;
    uint8_t *dst = frequency ? (uint8_t *)s->in_fft[ear] : (uint8_t *)(s->data_ir[ear] + start);
    size_t len = frequency ? s->n_fft * sizeof(AVComplexFloat) : s->sofa.n_samples * sizeof(float);
    return vive_sofalizer_ir((const uint8_t *)(job->raw[ear] + start),
                             s->sofa.ir_samples * sizeof(float), dst, len,
                             s->sofa.ir_samples, s->delay[ear][ch], gain, frequency, HAVE_BIGENDIAN);
}

bool vso_response_fft(uint64_t raw, uint64_t ch, uint64_t ear)
{
    SOFAlizerContext *s = sofa_job(raw)->ctx->priv;
    s->tx_fn[ear](s->fft[ear], s->out_fft[ear], s->in_fft[ear], sizeof(AVComplexFloat));
    memcpy(s->data_hrtf[ear] + ch * s->n_fft, s->out_fft[ear], s->n_fft * sizeof(AVComplexFloat));
    return true;
}

static int init(AVFilterContext *ctx)
{
    SOFAlizerContext *s = ctx->priv;
    uint64_t status;
    if (!vive_sofalizer_init((uintptr_t)ctx, !!s->filename, s->normalize, s->minphase,
                             s->interpolate, AVERROR(EINVAL), AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static int config_input(AVFilterLink *in)
{
    SOFAlizerContext *s = in->dst->priv;
    SofaSetup job = {.ctx = in->dst};
    uint64_t status = 0;
    bool ok = vive_sofalizer_config((uintptr_t)&job, in->sample_rate, in->ch_layout.nb_channels,
                  s->sofa.hrtf->N, s->framesize, s->type == FREQUENCY_DOMAIN, av_float2int(s->gain),
                  av_float2int(s->lfe_gain), av_float2int(s->rotation), av_float2int(s->elevation),
                  s->interpolate, AVERROR(EINVAL), AVERROR(ENOMEM), &status);
    for (int ear = 0; ear < 2; ear++)
        av_freep(&job.raw[ear]);
    if (!ok)
        return AVERROR_BUG;
    if (!status)
        av_log(in->dst, AV_LOG_DEBUG, "Samplerate: %d Channels to convolute: %d, Length of ringbuffer: %d x %d\n",
               in->sample_rate, s->n_conv, s->buffer_length, in->ch_layout.nb_channels);
    return (int)(int64_t)status;
}
