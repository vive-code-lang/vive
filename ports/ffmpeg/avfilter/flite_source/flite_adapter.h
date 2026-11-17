/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native Flite, libavfilter and mutex bindings for the checked speech source. */
#include "flite_source.h"

static FliteContext *vfl_context(uint64_t handle)
{
    return ((AVFilterContext *)(uintptr_t)handle)->priv;
}

bool vfl_lock(uint64_t *token)
{
    pthread_mutex_lock(&flite_mutex);
    *token = (uintptr_t)&flite_mutex;
    return true;
}

bool vfl_unlock(uint64_t token)
{
    pthread_mutex_unlock((AVMutex *)(uintptr_t)token);
    return true;
}

bool vfl_initialized(uint64_t *yes) { *yes = flite_inited; return true; }
bool vfl_start(uint64_t *code) { *code = flite_init(); return true; }
bool vfl_started(void) { flite_inited = 1; return true; }

bool vfl_print_voice(uint64_t ctx, uint64_t index, uint64_t comma)
{
    av_log((void *)(uintptr_t)ctx, AV_LOG_INFO, "%s%s", voice_entries[index].name, comma ? ", " : "\n");
    return true;
}

bool vfl_log(uint64_t handle, uint64_t issue, uint64_t code)
{
    AVFilterContext *ctx = (void *)(uintptr_t)handle;
    FliteContext *s = ctx->priv;
    switch (issue) {
    case 0: av_log(ctx, AV_LOG_ERROR, "flite initialization failed\n"); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "Could not register voice '%s'\n", s->voice_str); break;
    case 2:
        av_log(ctx, AV_LOG_ERROR, "Could not find voice '%s'\n", s->voice_str);
        av_log(ctx, AV_LOG_INFO, "Choose between the voices: ");
        break;
    case 3: av_log(ctx, AV_LOG_ERROR, "Both text and textfile options set: only one must be specified\n"); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "The text file '%s' could not be read: %s\n", s->textfile, av_err2str((int)code)); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "No speech text specified, specify the 'text' or 'textfile' option\n"); break;
    }
    return true;
}

bool vfl_matches(uint64_t ctx, uint64_t index, uint64_t *yes)
{
    *yes = !strcmp(voice_entries[index].name, vfl_context(ctx)->voice_str);
    return true;
}

bool vfl_entry(uint64_t index, uint64_t *voice, uint64_t *users)
{
    *voice = (uintptr_t)voice_entries[index].voice;
    *users = voice_entries[index].usage_count;
    return true;
}

bool vfl_register(uint64_t index, uint64_t *voice)
{
    *voice = (uintptr_t)voice_entries[index].register_fn(NULL);
    return true;
}

bool vfl_set_entry(uint64_t index, uint64_t voice, uint64_t users)
{
    voice_entries[index].voice = (cst_voice *)(uintptr_t)voice;
    voice_entries[index].usage_count = users;
    return true;
}

bool vfl_attach_voice(uint64_t ctx, uint64_t index, uint64_t voice)
{
    FliteContext *s = vfl_context(ctx);
    s->voice_entry = &voice_entries[index];
    s->voice = (cst_voice *)(uintptr_t)voice;
    return true;
}

bool vfl_unregister(uint64_t index, uint64_t voice)
{
    voice_entries[index].unregister_fn((cst_voice *)(uintptr_t)voice);
    return true;
}

bool vfl_map(uint64_t ctx, uint64_t *raw, uint64_t *length, uint64_t *code)
{
    uint8_t *data = NULL;
    size_t size = 0;
    *code = av_file_map(vfl_context(ctx)->textfile, &data, &size, 0, (void *)(uintptr_t)ctx);
    *raw = (uintptr_t)data;
    *length = size;
    return true;
}

bool vfl_unmap(uint64_t raw, uint64_t length)
{
    av_file_unmap((uint8_t *)(uintptr_t)raw, length);
    return true;
}

bool vfl_reserve(uint64_t ctx, uint64_t bytes)
{
    return (vfl_context(ctx)->text = av_malloc(bytes)) != NULL;
}

bool vfl_copy(uint64_t ctx, uint64_t raw, uint64_t length)
{
    return vive_flite_file_text((const uint8_t *)(uintptr_t)raw, length,
                                (uint8_t *)vfl_context(ctx)->text, length + 1);
}

static int audio_stream_chunk_by_word(const cst_wave *wave, int start, int size, int last,
                                      cst_audio_streaming_info *asi)
{
    uint64_t keep;
    return vive_flite_chunk((uintptr_t)asi->userdata, (uintptr_t)&wave->samples[start],
                            size, wave->num_channels, wave->sample_rate, &keep) && keep
           ? CST_AUDIO_STREAM_CONT : CST_AUDIO_STREAM_STOP;
}

bool vfl_new_stream(uint64_t ctx)
{
    return (vfl_context(ctx)->asi = new_audio_streaming_info()) != NULL;
}

bool vfl_attach_stream(uint64_t ctx)
{
    FliteContext *s = vfl_context(ctx);
    s->asi->asc = audio_stream_chunk_by_word;
    s->asi->userdata = s;
    feat_set(s->voice->features, "streaming_info", audio_streaming_info_val(s->asi));
    return true;
}

bool vfl_tokenize(uint64_t ctx, uint64_t first, uint64_t *line)
{
    FliteContext *s = vfl_context(ctx);
    *line = (uintptr_t)av_strtok(first ? s->text : NULL, "\n", &s->text_saveptr);
    return true;
}

bool vfl_speak(uint64_t ctx, uint64_t line)
{
    flite_text_to_speech((const char *)(uintptr_t)line, vfl_context(ctx)->voice, "none");
    return true;
}

bool vfl_wave_properties(uint64_t handle, uint64_t channels, uint64_t rate)
{
    FliteContext *s = (void *)(uintptr_t)handle;
    s->nb_channels = channels;
    s->sample_rate = rate;
    return true;
}

bool vfl_has_fifo(uint64_t handle, uint64_t *yes)
{
    *yes = ((FliteContext *)(uintptr_t)handle)->fifo != NULL;
    return true;
}

bool vfl_new_fifo(uint64_t handle, uint64_t count)
{
    FliteContext *s = (void *)(uintptr_t)handle;
    return (s->fifo = av_audio_fifo_alloc(AV_SAMPLE_FMT_S16, s->nb_channels, count)) != NULL;
}

bool vfl_write(uint64_t handle, uint64_t samples, uint64_t count)
{
    FliteContext *s = (void *)(uintptr_t)handle;
    void *const data[] = { (void *)(uintptr_t)samples };
    av_audio_fifo_write(s->fifo, data, count);
    return true;
}

bool vfl_destroy_fifo(uint64_t ctx)
{
    av_audio_fifo_free(vfl_context(ctx)->fifo);
    return true;
}

typedef struct FliteFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
} FliteFormats;

bool vfl_layout(uint64_t handle, uint64_t channels, uint64_t *code)
{
    FliteFormats *f = (void *)(uintptr_t)handle;
    AVChannelLayout layouts[2] = { 0 };
    av_channel_layout_default(&layouts[0], channels);
    *code = ff_set_common_channel_layouts_from_list2(f->ctx, f->in, f->out, layouts);
    return true;
}

bool vfl_s16(uint64_t handle, uint64_t *code)
{
    FliteFormats *f = (void *)(uintptr_t)handle;
    const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_NONE };
    *code = ff_set_sample_formats_from_list2(f->ctx, f->in, f->out, formats);
    return true;
}

bool vfl_rate(uint64_t handle, uint64_t rate, uint64_t *code)
{
    FliteFormats *f = (void *)(uintptr_t)handle;
    const int rates[] = { rate, -1 };
    *code = ff_set_common_samplerates_from_list2(f->ctx, f->in, f->out, rates);
    return true;
}

bool vfl_clock(uint64_t handle, uint64_t rate, uint64_t num, uint64_t den)
{
    AVFilterLink *link = (void *)(uintptr_t)handle;
    FliteContext *s = link->src->priv;
    link->sample_rate = rate;
    link->time_base = (AVRational){ num, den };
    av_log(link->src, AV_LOG_VERBOSE, "voice:%s fmt:%s sample_rate:%d\n", s->voice_str,
           av_get_sample_fmt_name(link->format), link->sample_rate);
    return true;
}

bool vfl_available(uint64_t ctx, uint64_t *count)
{
    *count = av_audio_fifo_size(vfl_context(ctx)->fifo);
    return true;
}

bool vfl_ready(uint64_t ctx, uint64_t priority)
{
    ff_filter_set_ready((AVFilterContext *)(uintptr_t)ctx, priority);
    return true;
}

bool vfl_finish(uint64_t ctx, uint64_t pts)
{
    ff_outlink_set_status(((AVFilterContext *)(uintptr_t)ctx)->outputs[0], AVERROR_EOF, pts);
    return true;
}

bool vfl_alloc_frame(uint64_t ctx, uint64_t count, uint64_t *raw)
{
    *raw = (uintptr_t)ff_get_audio_buffer(((AVFilterContext *)(uintptr_t)ctx)->outputs[0], count);
    return *raw != 0;
}

bool vfl_read(uint64_t ctx, uint64_t frame, uint64_t count)
{
    AVFrame *f = (void *)(uintptr_t)frame;
    av_audio_fifo_read(vfl_context(ctx)->fifo, (void **)f->extended_data, count);
    return true;
}

bool vfl_stamp(uint64_t ctx, uint64_t frame, uint64_t pts, uint64_t next, uint64_t rate)
{
    AVFrame *f = (void *)(uintptr_t)frame;
    f->pts = pts;
    f->sample_rate = rate;
    vfl_context(ctx)->pts = next;
    return true;
}

bool vfl_forward(uint64_t ctx, uint64_t frame, uint64_t *code)
{
    *code = ff_filter_frame(((AVFilterContext *)(uintptr_t)ctx)->outputs[0], (AVFrame *)(uintptr_t)frame);
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    FliteContext *s = ctx->priv;
    uint64_t code;
    return vive_flite_init((uintptr_t)ctx, s->list_voices, FF_ARRAY_ELEMS(voice_entries),
                           !!s->textfile, !!s->text, AVERROR(EINVAL), AVERROR_EXIT, AVERROR_EXTERNAL,
                           AVERROR_UNKNOWN, AVERROR(ENOMEM), AVERROR_BUG, &code) ? (int)code : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    FliteContext *s = ctx->priv;
    vive_flite_uninit((uintptr_t)ctx, s->voice_entry ? 1 + (s->voice_entry - voice_entries) : 0);
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    const FliteContext *s = ctx->priv;
    FliteFormats formats = { ctx, in, out };
    uint64_t code;
    return vive_flite_formats((uintptr_t)&formats, s->nb_channels, s->sample_rate, &code) ? (int)code : AVERROR_BUG;
}

static int config_props(AVFilterLink *link)
{
    FliteContext *s = link->src->priv;
    return vive_flite_config((uintptr_t)link, s->sample_rate) ? 0 : AVERROR_BUG;
}

static int activate(AVFilterContext *ctx)
{
    FliteContext *s = ctx->priv;
    uint64_t code;
    return vive_flite_activate((uintptr_t)ctx, s->pts, s->frame_nb_samples, s->sample_rate,
                               ff_outlink_frame_wanted(ctx->outputs[0]), FFERROR_NOT_READY,
                               AVERROR(ENOMEM), &code) ? (int)code : AVERROR_BUG;
}
