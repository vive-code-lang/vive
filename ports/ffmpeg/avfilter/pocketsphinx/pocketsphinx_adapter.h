/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg PocketSphinx ASR, Copyright (c) 2019 Paul B Mahol. */
#include "pocketsphinx_asr.h"
#include "libavutil/intfloat.h"

typedef struct ASRArguments {
    const ASRContext *options;
    char *items[15];
    int count;
} ASRArguments;

typedef struct ASRFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
} ASRFormats;

static ASRContext *vasr_state(uint64_t host) { return ((AVFilterContext *)(uintptr_t)host)->priv; }
static ps_decoder_t *vasr_ps(uint64_t raw) { return (ps_decoder_t *)(uintptr_t)raw; }
static bool vasr_arg(ASRArguments *args, const char *name, char *value)
{
    args->items[args->count++] = (char *)name;
    args->items[args->count++] = value;
    return true;
}
#define VASR_ARG(name) \
bool vasr_add_##name(uint64_t raw) \
{ \
    ASRArguments *args = (ASRArguments *)(uintptr_t)raw; \
    return vasr_arg(args, "-" #name, args->options->name); \
}
VASR_ARG(logfn)
VASR_ARG(hmm)
VASR_ARG(lm)
VASR_ARG(lmctl)
VASR_ARG(lmname)
VASR_ARG(dict)
#undef VASR_ARG
bool vasr_format_rate(uint64_t bits, uint64_t *str)
{
    *str = (uintptr_t)av_asprintf("%f", (double)av_int2float((uint32_t)bits));
    return true;
}
bool vasr_add_rate(uint64_t raw, uint64_t text)
{
    return vasr_arg((ASRArguments *)(uintptr_t)raw, "-samprate", (char *)(uintptr_t)text);
}
bool vasr_parse(uint64_t raw, uint64_t *config)
{
    ASRArguments *args = (ASRArguments *)(uintptr_t)raw;
    *config = (uintptr_t)cmd_ln_parse_r(NULL, ps_args(), args->count, args->items, 0);
    return true;
}
bool vasr_free_text(uint64_t raw) { av_free((void *)(uintptr_t)raw); return true; }
bool vasr_default_search(uint64_t raw) { ps_default_search_args((cmd_ln_t *)(uintptr_t)raw); return true; }
bool vasr_decoder(uint64_t raw, uint64_t *decoder)
{
    *decoder = (uintptr_t)ps_init((cmd_ln_t *)(uintptr_t)raw);
    return true;
}
bool vasr_install(uint64_t host, uint64_t config, uint64_t decoder)
{
    ASRContext *s = vasr_state(host);
    s->config = (cmd_ln_t *)(uintptr_t)config;
    s->ps = vasr_ps(decoder);
    return true;
}
bool vasr_detach(uint64_t host, uint64_t *config, uint64_t *decoder)
{
    ASRContext *s = vasr_state(host);
    *config = (uintptr_t)s->config; *decoder = (uintptr_t)s->ps;
    s->config = NULL; s->ps = NULL;
    return true;
}
bool vasr_free_config(uint64_t raw) { cmd_ln_free_r((cmd_ln_t *)(uintptr_t)raw); return true; }
bool vasr_free_decoder(uint64_t raw) { ps_free(vasr_ps(raw)); return true; }
bool vasr_s16(uint64_t raw, uint64_t *status)
{
    ASRFormats *f = (ASRFormats *)(uintptr_t)raw;
    static const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_NONE };
    *status = ff_set_sample_formats_from_list2(f->ctx, f->in, f->out, formats);
    return true;
}
bool vasr_mono(uint64_t raw, uint64_t *status)
{
    ASRFormats *f = (ASRFormats *)(uintptr_t)raw;
    static const AVChannelLayout layouts[] = { AV_CHANNEL_LAYOUT_MONO, { .nb_channels = 0 } };
    *status = ff_set_common_channel_layouts_from_list2(f->ctx, f->in, f->out, layouts);
    return true;
}
bool vasr_sample_rate(uint64_t raw, uint64_t rate, uint64_t *status)
{
    ASRFormats *f = (ASRFormats *)(uintptr_t)raw;
    int rates[] = { (int)rate, -1 };
    *status = ff_set_common_samplerates_from_list2(f->ctx, f->in, f->out, rates);
    return true;
}
bool vasr_begin(uint64_t ps) { ps_start_utt(vasr_ps(ps)); return true; }
bool vasr_process(uint64_t ps, const uint8_t *pcm, size_t size, uint64_t samples)
{
    ps_process_raw(vasr_ps(ps), (const int16_t *)pcm, samples, 0, 0);
    return true;
}
bool vasr_in_speech(uint64_t ps, uint64_t *active) { *active = ps_get_in_speech(vasr_ps(ps)); return true; }
bool vasr_end(uint64_t ps) { ps_end_utt(vasr_ps(ps)); return true; }
bool vasr_hypothesis(uint64_t ps, uint64_t *text) { *text = (uintptr_t)ps_get_hyp(vasr_ps(ps), NULL); return true; }
bool vasr_annotate(uint64_t raw, uint64_t text)
{
    av_dict_set(&((AVFrame *)(uintptr_t)raw)->metadata, "lavfi.asr.text", (const char *)(uintptr_t)text, 0);
    return true;
}
bool vasr_mark_speech(uint64_t host, uint64_t yes) { vasr_state(host)->utt_started = yes; return true; }
bool vasr_forward(uint64_t host, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(((AVFilterContext *)(uintptr_t)host)->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}

static av_cold int asr_init(AVFilterContext *ctx)
{
    ASRContext *s = ctx->priv;
    ASRArguments args = { .options = s };
    uint64_t status;
    return vive_asr_init((uintptr_t)ctx, (uintptr_t)&args, s->rate, AVERROR(ENOMEM), &status)
           ? (int)status : AVERROR_BUG;
}
static av_cold void asr_uninit(AVFilterContext *ctx) { av_assert0(vive_asr_close((uintptr_t)ctx)); }
static int config_input(AVFilterLink *in)
{
    ASRContext *s = in->dst->priv;
    return vive_asr_start((uintptr_t)s->ps) ? 0 : AVERROR_BUG;
}
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    ASRFormats f = { ctx, in, out };
    const ASRContext *s = ctx->priv;
    uint64_t status;
    return vive_asr_formats((uintptr_t)&f, s->rate, &status) ? (int)status : AVERROR_BUG;
}
static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    AVFilterContext *ctx = in->dst;
    const ASRContext *s = ctx->priv;
    uint64_t status;
    if (vive_asr_frame((uintptr_t)ctx, (uintptr_t)frame, (uintptr_t)s->ps, s->utt_started,
                       frame->data[0], (size_t)frame->nb_samples * sizeof(int16_t), &status))
        return (int)status;
    av_frame_free(&frame);
    return AVERROR_BUG;
}
