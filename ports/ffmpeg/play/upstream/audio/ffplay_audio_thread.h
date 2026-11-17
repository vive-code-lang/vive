/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg fftools/ffplay.c, copyright 2003 Fabrice Bellard. */
#include "ffplay/filter_pump.h"

static int configure_audio_filters(VideoState *is, const char *filters, int force_output_format);

typedef struct FFplayAudioThread {
    VideoState *is;
    AVFrame *frame;
    Frame *slot;
    FFplayFilterPump pump;
    int status;
} FFplayAudioThread;

#define AUDIO ((FFplayAudioThread *)(uintptr_t)handle)

bool ffplay_at_frame_new(uint64_t handle) { return (AUDIO->frame = av_frame_alloc()) != NULL; }

bool ffplay_at_decode(uint64_t handle, uint64_t *status)
{
    *status = decoder_decode_frame(&AUDIO->is->auddec, AUDIO->frame, NULL);
    return true;
}

bool ffplay_at_formats(uint64_t handle, uint64_t *oldfmt, uint64_t *oldch, uint64_t *fmt,
                       uint64_t *channels, uint64_t *oldrate, uint64_t *rate, uint64_t *serial)
{
    const struct AudioParams *old = &AUDIO->is->audio_filter_src;
    const AVFrame *frame = AUDIO->frame;
    *oldfmt = (int)old->fmt;
    *oldch = old->ch_layout.nb_channels;
    *fmt = frame->format;
    *channels = frame->ch_layout.nb_channels;
    *oldrate = old->freq;
    *rate = frame->sample_rate;
    *serial = AUDIO->is->auddec.pkt_serial;
    return true;
}

bool ffplay_at_layout_changed(uint64_t handle)
{
    return av_channel_layout_compare(&AUDIO->is->audio_filter_src.ch_layout, &AUDIO->frame->ch_layout) != 0;
}

bool ffplay_at_log_change(uint64_t handle, uint64_t previous)
{
    const struct AudioParams *old = &AUDIO->is->audio_filter_src;
    const AVFrame *frame = AUDIO->frame;
    char before[1024], after[1024];
    av_channel_layout_describe(&old->ch_layout, before, sizeof before);
    av_channel_layout_describe(&frame->ch_layout, after, sizeof after);
    av_log(NULL, AV_LOG_DEBUG,
           "Audio frame changed from rate:%d ch:%d fmt:%s layout:%s serial:%d to rate:%d ch:%d fmt:%s layout:%s serial:%d\n",
           old->freq, old->ch_layout.nb_channels, av_get_sample_fmt_name(old->fmt), before, (int)previous,
           frame->sample_rate, frame->ch_layout.nb_channels, av_get_sample_fmt_name(frame->format), after, AUDIO->is->auddec.pkt_serial);
    return true;
}

bool ffplay_at_set_format(uint64_t handle, uint64_t fmt) { AUDIO->is->audio_filter_src.fmt = (int)fmt; return true; }

bool ffplay_at_copy_layout(uint64_t handle, uint64_t *status)
{
    *status = av_channel_layout_copy(&AUDIO->is->audio_filter_src.ch_layout, &AUDIO->frame->ch_layout);
    return true;
}

bool ffplay_at_set_rate(uint64_t handle, uint64_t rate) { AUDIO->is->audio_filter_src.freq = (int)rate; return true; }

bool ffplay_at_configure(uint64_t handle, uint64_t *status)
{
    *status = configure_audio_filters(AUDIO->is, afilters, 1);
    return true;
}

bool ffplay_at_bind_pump(uint64_t handle, uint64_t *pump)
{
    VideoState *is = AUDIO->is;
    AUDIO->pump = (FFplayFilterPump){is, &is->auddec, is->in_audio_filter, is->out_audio_filter, AUDIO->frame, &AUDIO->status};
    *pump = (uintptr_t)&AUDIO->pump;
    return true;
}

bool ffplay_at_status(uint64_t handle, uint64_t *status) { *status = AUDIO->status; return true; }

bool ffplay_at_time_base(uint64_t handle, uint64_t *num, uint64_t *den)
{
    AVRational base = av_buffersink_get_time_base(AUDIO->is->out_audio_filter);
    *num = base.num;
    *den = base.den;
    return true;
}

bool ffplay_at_writable(uint64_t handle)
{
    return (AUDIO->slot = frame_queue_peek_writable(&AUDIO->is->sampq)) != NULL;
}

bool ffplay_at_timing(uint64_t handle, uint64_t *pts, uint64_t *present, uint64_t *pos,
                      uint64_t *serial, uint64_t *samples, uint64_t *rate)
{
    const AVFrame *frame = AUDIO->frame;
    const FrameData *data = frame->opaque_ref ? (const FrameData *)frame->opaque_ref->data : NULL;
    *pts = frame->pts;
    *present = data != NULL;
    *pos = data ? data->pkt_pos : 0;
    *serial = AUDIO->is->auddec.pkt_serial;
    *samples = frame->nb_samples;
    *rate = frame->sample_rate;
    return true;
}

bool ffplay_at_label(uint64_t handle, uint64_t pts, uint64_t pos, uint64_t serial, uint64_t duration)
{
    AUDIO->slot->pts = av_int2double(pts);
    AUDIO->slot->pos = (int64_t)pos;
    AUDIO->slot->serial = (int)serial;
    AUDIO->slot->duration = av_int2double(duration);
    return true;
}

bool ffplay_at_move(uint64_t handle) { av_frame_move_ref(AUDIO->slot->frame, AUDIO->frame); return true; }
bool ffplay_at_push(uint64_t handle) { frame_queue_push(&AUDIO->is->sampq); return true; }
bool ffplay_at_serial_changed(uint64_t handle) { return AUDIO->is->audioq.serial != AUDIO->is->auddec.pkt_serial; }
bool ffplay_at_release_graph(uint64_t handle) { avfilter_graph_free(&AUDIO->is->agraph); return true; }
bool ffplay_at_frame_free(uint64_t handle) { av_frame_free(&AUDIO->frame); return true; }
#undef AUDIO
