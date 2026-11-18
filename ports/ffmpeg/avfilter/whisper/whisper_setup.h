/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg Whisper filter, Copyright (c) 2025 Vittorio Palmisano. */
static AVFilterContext *vws_ctx(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
static WhisperContext *vws_state(uint64_t h) { return vws_ctx(h)->priv; }
static const AVClass whisper_class;

static void vws_sdk_log(enum ggml_log_level kind, const char *text, void *class_ref)
{
    uint64_t level;
    if (vive_whisper_log_level(kind, GGML_LOG_LEVEL_ERROR, GGML_LOG_LEVEL_WARN,
                            AV_LOG_ERROR, AV_LOG_WARNING, AV_LOG_DEBUG, &level))
        av_log(class_ref, (int)level, "%s", text);
}
static void vws_load_backend(void)
{
    /* The SDK retains its process-wide logger beyond any one filter's lifetime. */
    static const AVClass *log_class = &whisper_class;
    ggml_backend_load_all();
    whisper_log_set(vws_sdk_log, &log_class);
}
bool vws_sdk(uint64_t h)
{
    static AVOnce once = AV_ONCE_INIT;
    ff_thread_once(&once, vws_load_backend);
    return true;
}
bool vws_model(uint64_t h)
{
    WhisperContext *s = vws_state(h);
    struct whisper_context_params params = whisper_context_default_params();
    params.use_gpu = s->use_gpu;
    params.gpu_device = s->gpu_device;
    s->ctx_wsp = whisper_init_from_file_with_params(s->model_path, params);
    return s->ctx_wsp != NULL;
}
bool vws_queue(uint64_t h, uint64_t capacity)
{
    WhisperContext *s = vws_state(h);
    s->audio_buffer_queue_size = capacity;
    s->audio_buffer = av_malloc_array(capacity, sizeof(*s->audio_buffer));
    return s->audio_buffer != NULL;
}
bool vws_vad(uint64_t h, uint64_t speech, uint64_t silence, uint64_t maximum)
{
    WhisperContext *s = vws_state(h);
    struct whisper_vad_context_params opts = whisper_vad_default_context_params();
    opts.n_threads = ff_filter_get_nb_threads(vws_ctx(h));
    opts.gpu_device = s->gpu_device;
    s->ctx_vad = whisper_vad_init_from_file_with_params(s->vad_model_path, opts);
    s->vad_params = whisper_vad_default_params();
    s->vad_params.threshold = s->vad_threshold;
    s->vad_params.min_speech_duration_ms = (int)speech;
    s->vad_params.min_silence_duration_ms = (int)silence;
    s->vad_params.max_speech_duration_s = maximum;
    s->vad_params.speech_pad_ms = 0;
    s->vad_params.samples_overlap = 0;
    return true;
}
bool vws_begin_clock(uint64_t h) { vws_state(h)->next_pts = AV_NOPTS_VALUE; return true; }
bool vws_destination(uint64_t h, uint64_t pipe, uint64_t *code)
{
    WhisperContext *s = vws_state(h);
    int rc = avio_open(&s->avio_context, pipe ? "pipe:1" : s->destination, AVIO_FLAG_WRITE);
    if (rc < 0) av_log(vws_ctx(h), AV_LOG_ERROR, "Could not open %s: %s\n", s->destination, av_err2str(rc));
    else s->avio_context->direct = AVIO_FLAG_DIRECT;
    *code = rc;
    return true;
}
bool vws_note(uint64_t h, uint64_t kind)
{
    AVFilterContext *ctx = vws_ctx(h);
    WhisperContext *s = ctx->priv;
    switch (kind) {
    case 0: av_log(ctx, AV_LOG_ERROR, "No whisper model path specified. Use the 'model' option.\n"); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "Failed to initialize whisper context from model: %s\n", s->model_path); break;
    case 2: av_log(ctx, AV_LOG_WARNING, "Remaining audio buffer %d samples (%d seconds) after stopping\n",
                   s->audio_buffer_fill_size, s->audio_buffer_fill_size / WHISPER_SAMPLE_RATE); break;
    default: av_log(ctx, AV_LOG_INFO, "Whisper filter initialized: model: %s lang: %s queue: %" PRId64 " ms\n",
                    s->model_path, s->language, s->queue / 1000); break;
    }
    return true;
}
bool vws_free_vad(uint64_t h)
{
    WhisperContext *s = vws_state(h);
    if (s->ctx_vad) whisper_vad_free(s->ctx_vad);
    s->ctx_vad = NULL;
    return true;
}
bool vws_free_model(uint64_t h)
{
    WhisperContext *s = vws_state(h);
    if (s->ctx_wsp) whisper_free(s->ctx_wsp);
    s->ctx_wsp = NULL;
    return true;
}
bool vws_free_queue(uint64_t h) { av_freep(&vws_state(h)->audio_buffer); return true; }
bool vws_close_dest(uint64_t h)
{
    WhisperContext *s = vws_state(h);
    if (s->avio_context) avio_closep(&s->avio_context);
    return true;
}
static int init(AVFilterContext *ctx)
{
    WhisperContext *s = ctx->priv;
    const char *path = s->destination ? s->destination : "";
    uint64_t rc;
    return vive_whisper_init((uintptr_t)ctx, s->model_path != NULL, s->vad_model_path != NULL,
                          s->queue, s->vad_min_speech_duration, s->vad_min_silence_duration,
                          WHISPER_SAMPLE_RATE, AV_TIME_BASE, (const uint8_t *)path, strlen(path),
                          AVERROR(EINVAL), AVERROR(EIO), AVERROR(ENOMEM), &rc) ? (int)rc : AVERROR_BUG;
}
static void uninit(AVFilterContext *ctx)
{
    const WhisperContext *s = ctx->priv;
    vive_whisper_close((uintptr_t)ctx, s->audio_buffer_fill_size);
}

typedef struct { const AVFilterContext *ctx; AVFilterFormatsConfig **in, **out; } VwsFormats;
static VwsFormats *vws_formats(uint64_t h) { return (VwsFormats *)(uintptr_t)h; }
bool vws_floats(uint64_t h, uint64_t *code)
{
    VwsFormats *f = vws_formats(h);
    static const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_NONE };
    *code = ff_set_sample_formats_from_list2(f->ctx, f->in, f->out, formats);
    return true;
}
bool vws_mono(uint64_t h, uint64_t *code)
{
    VwsFormats *f = vws_formats(h);
    AVChannelLayout channels[] = { FF_COUNT2LAYOUT(1), { 0 } };
    *code = ff_set_common_channel_layouts_from_list2(f->ctx, f->in, f->out, channels);
    return true;
}
bool vws_rate(uint64_t h, uint64_t *code)
{
    VwsFormats *f = vws_formats(h);
    static const int rates[] = { WHISPER_SAMPLE_RATE, -1 };
    *code = ff_set_common_samplerates_from_list2(f->ctx, f->in, f->out, rates);
    return true;
}
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    VwsFormats f = { ctx, in, out };
    uint64_t rc;
    return vive_whisper_formats((uintptr_t)&f, &rc) ? (int)rc : AVERROR_BUG;
}
