/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "libavutil/intfloat.h"
#include "libavutil/avassert.h"
#include <vive_ffplay_session.h>
#include <ffplay_session_abi.h>

typedef struct FFplayComponentTrack {
    int *last, *index;
    AVStream **stream;
    Decoder *decoder;
    PacketQueue *queue;
    const char *forced_codec;
    int (*worker)(void *);
    const char *name;
} FFplayComponentTrack;

typedef struct FFplayComponent {
    VideoState *is;
    AVStream *stream;
    AVCodecContext *ctx;
    const AVCodec *codec;
    FFplayComponentTrack tracks[AVMEDIA_TYPE_NB], *track;
    AVDictionary *opts;
    AVChannelLayout layout;
    int sample_rate;
    enum AVHWDeviceType hardware_type;
    AVBufferRef *vulkan;
} FFplayComponent;

static FFplayComponent *ff_component(uint64_t job)
{
    return (FFplayComponent *)(uintptr_t)job;
}

bool ffplay_component_settings(uint64_t job, uint64_t *count, uint64_t *requested, uint64_t *invalid)
{
    *count = ff_component(job)->is->ic->nb_streams;
    *requested = lowres;
    *invalid = AVERROR(EINVAL);
    return true;
}

bool ffplay_component_allocate(uint64_t job, uint64_t index, uint64_t *reason)
{
    FFplayComponent *c = ff_component(job);
    c->stream = c->is->ic->streams[index];
    c->ctx = avcodec_alloc_context3(NULL);
    if (!c->ctx) {
        *reason = AVERROR(ENOMEM);
        return false;
    }
    return true;
}

bool ffplay_component_parameters(uint64_t job, uint64_t *code)
{
    FFplayComponent *c = ff_component(job);
    *code = avcodec_parameters_to_context(c->ctx, c->stream->codecpar);
    return true;
}

bool ffplay_component_decoder(uint64_t job, uint64_t *kind)
{
    FFplayComponent *c = ff_component(job);
    c->ctx->pkt_timebase = c->stream->time_base;
    c->codec = avcodec_find_decoder(c->ctx->codec_id);
    *kind = c->ctx->codec_type;
    return true;
}

bool ffplay_component_remember(uint64_t job, uint64_t kind, uint64_t index)
{
    FFplayComponent *c = ff_component(job);
    c->track = &c->tracks[kind];
    *c->track->last = (int)index;
    return c->track->forced_codec != NULL;
}

bool ffplay_component_named_decoder(uint64_t job)
{
    FFplayComponent *c = ff_component(job);
    c->codec = avcodec_find_decoder_by_name(c->track->forced_codec);
    return true;
}

bool ffplay_component_found(uint64_t job) { return ff_component(job)->codec != NULL; }

bool ffplay_component_missing(uint64_t job)
{
    FFplayComponent *c = ff_component(job);
    if (c->track && c->track->forced_codec)
        av_log(NULL, AV_LOG_WARNING, "No codec could be found with name '%s'\n", c->track->forced_codec);
    else
        av_log(NULL, AV_LOG_WARNING, "No decoder could be found for codec %s\n", avcodec_get_name(c->ctx->codec_id));
    return true;
}

bool ffplay_component_limits(uint64_t job, uint64_t *maximum, uint64_t *is_fast)
{
    FFplayComponent *c = ff_component(job);
    c->ctx->codec_id = c->codec->id;
    *maximum = c->codec->max_lowres;
    *is_fast = fast;
    return true;
}

bool ffplay_component_warn_lowres(uint64_t job, uint64_t maximum)
{
    av_log(ff_component(job)->ctx, AV_LOG_WARNING,
           "The maximum value for lowres supported by the decoder is %d\n", (int)maximum);
    return true;
}

bool ffplay_component_set_lowres(uint64_t job, uint64_t value)
{
    ff_component(job)->ctx->lowres = (int)value;
    return true;
}

bool ffplay_component_set_fast(uint64_t job)
{
    ff_component(job)->ctx->flags2 |= AV_CODEC_FLAG2_FAST;
    return true;
}

bool ffplay_component_options(uint64_t job, uint64_t *code)
{
    FFplayComponent *c = ff_component(job);
    *code = filter_codec_opts(codec_opts, c->ctx->codec_id, c->is->ic, c->stream, c->codec, &c->opts, NULL);
    return true;
}

bool ffplay_component_has_threads(uint64_t job)
{
    return av_dict_get(ff_component(job)->opts, "threads", NULL, 0) != NULL;
}

bool ffplay_component_auto_threads(uint64_t job)
{
    av_dict_set(&ff_component(job)->opts, "threads", "auto", 0);
    return true;
}

bool ffplay_component_lowres_option(uint64_t job, uint64_t value)
{
    av_dict_set_int(&ff_component(job)->opts, "lowres", (int64_t)value, 0);
    return true;
}

bool ffplay_component_copy_opaque(uint64_t job)
{
    av_dict_set(&ff_component(job)->opts, "flags", "+copy_opaque", AV_DICT_MULTIKEY);
    return true;
}

bool ffplay_component_hardware(uint64_t job)
{
    ff_component(job)->ctx->hw_device_ctx = NULL;
    return hwaccel != NULL;
}

bool ffplay_component_hardware_type(uint64_t job)
{
    FFplayComponent *c = ff_component(job);
    c->hardware_type = av_hwdevice_find_type_by_name(hwaccel);
    return c->hardware_type != AV_HWDEVICE_TYPE_NONE;
}

bool ffplay_component_renderer(void) { return vk_renderer != NULL; }

bool ffplay_component_unsupported(uint64_t *code)
{
    *code = AVERROR(ENOTSUP);
    return true;
}

bool ffplay_component_no_renderer(void)
{
    av_log(NULL, AV_LOG_ERROR, "Vulkan renderer is not available\n");
    return true;
}

bool ffplay_component_renderer_device(uint64_t job, uint64_t *code)
{
    *code = vk_renderer_get_hw_dev(vk_renderer, &ff_component(job)->vulkan);
    return true;
}

bool ffplay_component_derive_device(uint64_t job, uint64_t *code, uint64_t *unimplemented)
{
    FFplayComponent *c = ff_component(job);
    *code = av_hwdevice_ctx_create_derived(&c->ctx->hw_device_ctx, c->hardware_type, c->vulkan, 0);
    *unimplemented = AVERROR(ENOSYS);
    return true;
}

bool ffplay_component_derivation_warning(void)
{
    av_log(NULL, AV_LOG_WARNING, "Derive %s from vulkan not supported.\n", hwaccel);
    return true;
}

bool ffplay_component_create_device(uint64_t job, uint64_t *code)
{
    FFplayComponent *c = ff_component(job);
    *code = av_hwdevice_ctx_create(&c->ctx->hw_device_ctx, c->hardware_type, NULL, NULL, 0);
    return true;
}

bool ffplay_component_open_codec(uint64_t job, uint64_t *code)
{
    FFplayComponent *c = ff_component(job);
    *code = avcodec_open2(c->ctx, c->codec, &c->opts);
    return true;
}

bool ffplay_component_check_options(uint64_t job, uint64_t *code)
{
    *code = check_avoptions(ff_component(job)->opts);
    return true;
}

bool ffplay_component_enable_stream(uint64_t job, uint64_t *kind)
{
    FFplayComponent *c = ff_component(job);
    c->is->eof = 0;
    c->stream->discard = AVDISCARD_DEFAULT;
    *kind = c->ctx->codec_type;
    return true;
}

bool ffplay_component_source_layout(uint64_t job, uint64_t *code)
{
    FFplayComponent *c = ff_component(job);
    c->is->audio_filter_src.freq = c->ctx->sample_rate;
    *code = av_channel_layout_copy(&c->is->audio_filter_src.ch_layout, &c->ctx->ch_layout);
    return true;
}

bool ffplay_component_audio_filters(uint64_t job, uint64_t *code)
{
    FFplayComponent *c = ff_component(job);
    c->is->audio_filter_src.fmt = c->ctx->sample_fmt;
    *code = configure_audio_filters(c->is, afilters, 0);
    return true;
}

bool ffplay_component_sink_layout(uint64_t job, uint64_t *code)
{
    FFplayComponent *c = ff_component(job);
    AVFilterContext *sink = c->is->out_audio_filter;
    c->sample_rate = av_buffersink_get_sample_rate(sink);
    *code = av_buffersink_get_ch_layout(sink, &c->layout);
    return true;
}

bool ffplay_component_open_audio(uint64_t job, uint64_t *capacity)
{
    FFplayComponent *c = ff_component(job);
    *capacity = audio_open(c->is, &c->layout, c->sample_rate, &c->is->audio_tgt);
    return true;
}

bool ffplay_component_audio_buffer(uint64_t job, uint64_t capacity, uint64_t *rate)
{
    VideoState *is = ff_component(job)->is;
    is->audio_hw_buf_size = (int)capacity;
    is->audio_src = is->audio_tgt;
    is->audio_buf_size = 0;
    is->audio_buf_index = 0;
    *rate = is->audio_tgt.bytes_per_sec;
    return true;
}

bool ffplay_component_sync_parameters(uint64_t job, uint64_t coefficient, uint64_t threshold)
{
    VideoState *is = ff_component(job)->is;
    is->audio_diff_avg_coef = av_int2double(coefficient);
    is->audio_diff_avg_count = 0;
    is->audio_diff_threshold = av_int2double(threshold);
    return true;
}

bool ffplay_component_publish(uint64_t job, uint64_t kind, uint64_t index)
{
    FFplayComponent *c = ff_component(job);
    c->track = &c->tracks[kind];
    *c->track->index = (int)index;
    *c->track->stream = c->stream;
    return true;
}

bool ffplay_component_init_decoder(uint64_t job, uint64_t *code)
{
    FFplayComponent *c = ff_component(job);
    *code = decoder_init(c->track->decoder, c->ctx, c->track->queue, c->is->continue_read_thread);
    return true;
}

bool ffplay_component_no_timestamps(uint64_t job)
{
    return !!(ff_component(job)->is->ic->iformat->flags & AVFMT_NOTIMESTAMPS);
}

bool ffplay_component_initial_timestamp(uint64_t job)
{
    FFplayComponent *c = ff_component(job);
    c->is->auddec.start_pts = c->stream->start_time;
    c->is->auddec.start_pts_tb = c->stream->time_base;
    return true;
}

bool ffplay_component_start_decoder(uint64_t job, uint64_t *code)
{
    FFplayComponent *c = ff_component(job);
    *code = decoder_start(c->track->decoder, c->track->worker, c->track->name, c->is);
    return true;
}

bool ffplay_component_resume_audio(void)
{
    SDL_PauseAudioDevice(audio_dev, 0);
    return true;
}

bool ffplay_component_queue_cover(uint64_t job)
{
    ff_component(job)->is->queue_attachments_req = 1;
    return true;
}

bool ffplay_component_free_context(uint64_t job)
{
    avcodec_free_context(&ff_component(job)->ctx);
    return true;
}

bool ffplay_component_release_setup(uint64_t job)
{
    FFplayComponent *c = ff_component(job);
    av_channel_layout_uninit(&c->layout);
    av_dict_free(&c->opts);
    return true;
}

static int stream_component_open(VideoState *is, int stream_index)
{
    FFplayComponent c = {
        .is = is,
        .tracks = {
            [AVMEDIA_TYPE_VIDEO] = {
                &is->last_video_stream, &is->video_stream, &is->video_st, &is->viddec,
                &is->videoq, video_codec_name, video_thread, "video_decoder",
            },
            [AVMEDIA_TYPE_AUDIO] = {
                &is->last_audio_stream, &is->audio_stream, &is->audio_st, &is->auddec,
                &is->audioq, audio_codec_name, audio_thread, "audio_decoder",
            },
            [AVMEDIA_TYPE_SUBTITLE] = {
                &is->last_subtitle_stream, &is->subtitle_stream, &is->subtitle_st, &is->subdec,
                &is->subtitleq, subtitle_codec_name, subtitle_thread, "subtitle_decoder",
            },
        },
    };
    uint64_t status;
    av_assert0(vive_play_component_open((uintptr_t)&c, (int64_t)stream_index, &status));
    return (int)status;
}
