/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"
#include "vive_ffplay_refresh.h"

typedef struct FFplayFrameRefresh {
    FFplayPictureFront picture;
    FFplayVisualRefresh visual;
    FFplaySubtitleRetirement subtitles;
} FFplayFrameRefresh;

static FFplayFrameRefresh *frame_refresh(uint64_t frame)
{
    return (FFplayFrameRefresh *)(uintptr_t)frame;
}

static VideoState *refresh_player(uint64_t frame)
{
    return frame_refresh(frame)->picture.state;
}

bool vive_ffplay_refresh_paused(uint64_t frame)
{
    return refresh_player(frame)->paused;
}

bool vive_ffplay_refresh_master_type(uint64_t frame, uint64_t *kind)
{
    *kind = get_master_sync_type(refresh_player(frame));
    return true;
}

bool vive_ffplay_refresh_realtime(uint64_t frame)
{
    return refresh_player(frame)->realtime;
}

bool vive_ffplay_refresh_packets(uint64_t frame, uint64_t audio, uint64_t *active, uint64_t *count)
{
    VideoState *is = refresh_player(frame);
    *active = (audio ? is->audio_stream : is->video_stream) >= 0;
    *count = *active ? (audio ? is->audioq.nb_packets : is->videoq.nb_packets) : 0;
    return true;
}

bool vive_ffplay_refresh_speed(uint64_t frame, uint64_t *value)
{
    *value = av_double2int(refresh_player(frame)->extclk.speed);
    return true;
}

bool vive_ffplay_refresh_adjust(uint64_t frame, uint64_t value)
{
    set_clock_speed(&refresh_player(frame)->extclk, av_int2double(value));
    return true;
}

bool vive_ffplay_refresh_visual(uint64_t frame, uint64_t *handle, uint64_t *disabled,
                               uint64_t *video, uint64_t *audio)
{
    VideoState *is = refresh_player(frame);
    *handle = (uintptr_t)&frame_refresh(frame)->visual;
    *disabled = !!display_disable;
    *video = is->show_mode == SHOW_MODE_VIDEO;
    *audio = is->audio_st != NULL;
    return true;
}

bool vive_ffplay_refresh_video(uint64_t frame)
{
    return refresh_player(frame)->video_st != NULL;
}

bool vive_ffplay_refresh_front(uint64_t frame, uint64_t *handle)
{
    *handle = (uintptr_t)&frame_refresh(frame)->picture;
    return true;
}

bool vive_ffplay_refresh_preceding(uint64_t frame, uint64_t *duration)
{
    FFplayPictureFront *front = &frame_refresh(frame)->picture;
    *duration = av_double2int(vp_duration(front->state, front->previous, front->current));
    return true;
}

bool vive_ffplay_refresh_delay(uint64_t frame, uint64_t duration, uint64_t *delay)
{
    *delay = av_double2int(compute_target_delay(av_int2double(duration), refresh_player(frame)));
    return true;
}

bool vive_ffplay_refresh_ticks(uint64_t *value)
{
    *value = (uint64_t)av_gettime_relative();
    return true;
}

bool vive_ffplay_refresh_schedule(uint64_t frame, uint64_t delay, uint64_t now, uint64_t *timer,
                                 uint64_t *remaining, uint64_t *state)
{
    FFplayVisualRefresh *visual = &frame_refresh(frame)->visual;
    return vive_play_refresh_schedule(av_double2int(visual->player->frame_timer), delay, now,
                                      av_double2int(*visual->remaining_time), timer, remaining, state);
}

bool vive_ffplay_refresh_set_timer(uint64_t frame, uint64_t timer)
{
    refresh_player(frame)->frame_timer = av_int2double(timer);
    return true;
}

bool vive_ffplay_refresh_deadline(uint64_t frame, uint64_t remaining)
{
    *frame_refresh(frame)->visual.remaining_time = av_int2double(remaining);
    return true;
}

bool vive_ffplay_refresh_following(uint64_t frame, uint64_t *duration)
{
    FFplayPictureFront *front = &frame_refresh(frame)->picture;
    FrameQueue *pictures = &front->state->pictq;
    if (frame_queue_nb_remaining(pictures) <= 1)
        return false;
    *duration = av_double2int(vp_duration(front->state, front->current, frame_queue_peek_next(pictures)));
    return true;
}

bool vive_ffplay_refresh_drop_mode(uint64_t frame, uint64_t *step, uint64_t *policy)
{
    *step = refresh_player(frame)->step;
    *policy = (uint64_t)(int64_t)framedrop;
    return true;
}

bool vive_ffplay_refresh_late(uint64_t frame, uint64_t step, uint64_t policy, uint64_t video_master,
                             uint64_t now, uint64_t duration, uint64_t *drop)
{
    return vive_play_refresh_drop(step, policy, video_master, now,
                                  av_double2int(refresh_player(frame)->frame_timer), duration, drop);
}

bool vive_ffplay_refresh_discard(uint64_t frame)
{
    VideoState *is = refresh_player(frame);
    is->frame_drops_late++;
    frame_queue_next(&is->pictq);
    return true;
}

bool vive_ffplay_refresh_subtitle(uint64_t frame, uint64_t *handle)
{
    if (!refresh_player(frame)->subtitle_st)
        return false;
    *handle = (uintptr_t)&frame_refresh(frame)->subtitles;
    return true;
}

bool vive_ffplay_refresh_stepping(uint64_t frame)
{
    return refresh_player(frame)->step;
}

bool vive_ffplay_refresh_toggle_pause(uint64_t frame)
{
    stream_toggle_pause(refresh_player(frame));
    return true;
}

bool vive_ffplay_refresh_visible(uint64_t frame, uint64_t *disabled, uint64_t *force,
                                uint64_t *video, uint64_t *shown)
{
    VideoState *is = refresh_player(frame);
    *disabled = !!display_disable;
    *force = !!is->force_refresh;
    *video = is->show_mode == SHOW_MODE_VIDEO;
    *shown = !!is->pictq.rindex_shown;
    return true;
}

bool vive_ffplay_refresh_display(uint64_t frame)
{
    video_display(refresh_player(frame));
    return true;
}

bool vive_ffplay_refresh_clear_force(uint64_t frame)
{
    refresh_player(frame)->force_refresh = 0;
    return true;
}

static int64_t ffplay_status_timestamp;

bool vive_ffplay_refresh_status_mode(uint64_t *mode)
{
    *mode = show_status;
    return true;
}

bool vive_ffplay_refresh_last_status(uint64_t *previous)
{
    *previous = ffplay_status_timestamp;
    return true;
}

bool vive_ffplay_refresh_status_streams(uint64_t frame, uint64_t *audio, uint64_t *video,
                                      uint64_t *aq, uint64_t *vq, uint64_t *sq)
{
    VideoState *is = refresh_player(frame);
    *audio = is->audio_st != NULL;
    *video = is->video_st != NULL;
    *aq = *audio ? is->audioq.size : 0;
    *vq = *video ? is->videoq.size : 0;
    *sq = is->subtitle_st ? is->subtitleq.size : 0;
    return true;
}

bool vive_ffplay_refresh_read_clock(uint64_t frame, uint64_t source, uint64_t *bits)
{
    VideoState *is = refresh_player(frame);
    *bits = av_double2int(source == 0 ? get_clock(&is->audclk) :
                         source == 1 ? get_clock(&is->vidclk) : get_master_clock(is));
    return true;
}

bool vive_ffplay_refresh_drops(uint64_t frame, uint64_t *early, uint64_t *late)
{
    VideoState *is = refresh_player(frame);
    *early = is->frame_drops_early;
    *late = is->frame_drops_late;
    return true;
}

bool vive_ffplay_refresh_log_level(uint64_t *level, uint64_t *info)
{
    *level = (uint64_t)(int64_t)av_log_get_level();
    *info = AV_LOG_INFO;
    return true;
}

bool vive_ffplay_refresh_report(uint64_t frame, uint64_t master, uint64_t difference, uint64_t label,
                               uint64_t dropped, uint64_t aq, uint64_t vq, uint64_t sq, uint64_t direct)
{
    static const char *const labels[] = { "   ", "M-A", "M-V", "A-V" };
    AVBPrint buf;
    av_bprint_init(&buf, 0, AV_BPRINT_SIZE_AUTOMATIC);
    av_bprintf(&buf, "%7.2f %s:%7.3f fd=%4d aq=%5dKB vq=%5dKB sq=%5dB \r",
               av_int2double(master), labels[label], av_int2double(difference),
               (int)dropped, (int)aq, (int)vq, (int)sq);
    if (direct)
        fprintf(stderr, "%s", buf.str);
    else
        av_log(NULL, AV_LOG_INFO, "%s", buf.str);
    fflush(stderr);
    av_bprint_finalize(&buf, NULL);
    return true;
}

bool vive_ffplay_refresh_remember(uint64_t now)
{
    ffplay_status_timestamp = (int64_t)now;
    return true;
}
