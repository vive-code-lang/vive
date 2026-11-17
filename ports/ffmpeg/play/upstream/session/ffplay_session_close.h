/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "libavutil/avassert.h"
#include <vive_ffplay_session.h>
#include <ffplay_session_abi.h>

static VideoState *session_state(uint64_t state) { return (VideoState *)(uintptr_t)state; }

typedef struct SessionTrack {
    AVStream **stream;
    int *index;
    Decoder *decoder;
    PacketQueue *packets;
    FrameQueue *frames;
    int capacity, keep;
} SessionTrack;

static SessionTrack session_track(uint64_t state, uint64_t kind)
{
    VideoState *s = session_state(state);
    switch (kind) {
    case AVMEDIA_TYPE_VIDEO:
        return (SessionTrack){ &s->video_st, &s->video_stream, &s->viddec, &s->videoq, &s->pictq,
                               VIDEO_PICTURE_QUEUE_SIZE, 1 };
    case AVMEDIA_TYPE_AUDIO:
        return (SessionTrack){ &s->audio_st, &s->audio_stream, &s->auddec, &s->audioq, &s->sampq,
                               SAMPLE_QUEUE_SIZE, 1 };
    default:
        return (SessionTrack){ &s->subtitle_st, &s->subtitle_stream, &s->subdec, &s->subtitleq, &s->subpq,
                               SUBPICTURE_QUEUE_SIZE, 0 };
    }
}

bool ffplay_session_stream_type(uint64_t state, uint64_t index, uint64_t *kind)
{
    AVFormatContext *ic = session_state(state)->ic;
    if ((int64_t)index < 0 || index >= ic->nb_streams) return false;
    *kind = (int64_t)ic->streams[index]->codecpar->codec_type;
    return true;
}

bool ffplay_session_stop_decoder(uint64_t state, uint64_t kind)
{
    SessionTrack t = session_track(state, kind);
    decoder_abort(t.decoder, t.frames);
    return true;
}

bool ffplay_session_destroy_decoder(uint64_t state, uint64_t kind)
{
    decoder_destroy(session_track(state, kind).decoder);
    return true;
}

bool ffplay_session_close_audio(void) { SDL_CloseAudioDevice(audio_dev); return true; }

bool ffplay_session_free_resampler(uint64_t state)
{
    swr_free(&session_state(state)->swr_ctx);
    return true;
}

bool ffplay_session_free_audio(uint64_t state)
{
    VideoState *s = session_state(state);
    av_freep(&s->audio_buf1);
    s->audio_buf1_size = 0; s->audio_buf = NULL;
    return true;
}

bool ffplay_session_has_transform(uint64_t state) { return session_state(state)->rdft != NULL; }

bool ffplay_session_free_transform(uint64_t state)
{
    VideoState *s = session_state(state);
    av_tx_uninit(&s->rdft);
    av_freep(&s->real_data);
    av_freep(&s->rdft_data);
    s->rdft = NULL;
    s->rdft_bits = 0;
    return true;
}

bool ffplay_session_discard_stream(uint64_t state, uint64_t index)
{
    session_state(state)->ic->streams[index]->discard = AVDISCARD_ALL;
    return true;
}

bool ffplay_session_detach(uint64_t state, uint64_t kind)
{
    SessionTrack t = session_track(state, kind);
    *t.stream = NULL; *t.index = -1;
    return true;
}

bool ffplay_session_stop_reader(uint64_t state) { session_state(state)->abort_request = 1; return true; }

bool ffplay_session_join_reader(uint64_t state)
{
    SDL_WaitThread(session_state(state)->read_tid, NULL);
    return true;
}

bool ffplay_session_current_index(uint64_t state, uint64_t kind, uint64_t *index)
{
    *index = (int64_t)*session_track(state, kind).index;
    return true;
}

bool ffplay_session_close_input(uint64_t state) { avformat_close_input(&session_state(state)->ic); return true; }

bool ffplay_session_destroy_packets(uint64_t state, uint64_t kind)
{
    packet_queue_destroy(session_track(state, kind).packets);
    return true;
}

bool ffplay_session_free_empty_fifo(uint64_t state, uint64_t kind)
{
    av_fifo_freep2(&session_track(state, kind).packets->pkt_list);
    return true;
}

bool ffplay_session_packet_sync(uint64_t state, uint64_t kind, uint64_t *mutex, uint64_t *condition)
{
    const PacketQueue *queue = session_track(state, kind).packets;
    *mutex = (uintptr_t)queue->mutex;
    *condition = (uintptr_t)queue->cond;
    return true;
}

bool ffplay_session_free_mutex(uint64_t mutex) { SDL_DestroyMutex((void *)(uintptr_t)mutex); return true; }
bool ffplay_session_free_condition(uint64_t cond) { SDL_DestroyCond((void *)(uintptr_t)cond); return true; }

bool ffplay_session_destroy_frames(uint64_t state, uint64_t kind)
{
    frame_queue_destroy(session_track(state, kind).frames);
    return true;
}

bool ffplay_session_destroy_condition(uint64_t state)
{
    SDL_DestroyCond(session_state(state)->continue_read_thread);
    return true;
}

bool ffplay_session_free_scale(uint64_t state)
{
    sws_freeContext(session_state(state)->sub_convert_ctx);
    return true;
}

bool ffplay_session_free_filename(uint64_t state) { av_free(session_state(state)->filename); return true; }

bool ffplay_session_texture(uint64_t state, uint64_t layer, uint64_t *handle)
{
    VideoState *s = session_state(state);
    SDL_Texture *textures[] = { s->vis_texture, s->vid_texture, s->sub_texture };
    *handle = (uintptr_t)textures[layer];
    return true;
}

bool ffplay_session_destroy_texture(uint64_t handle) { SDL_DestroyTexture((void *)(uintptr_t)handle); return true; }
bool ffplay_session_free_state(uint64_t state) { av_free(session_state(state)); return true; }

bool ffplay_session_display_objects(uint64_t *r, uint64_t *vk, uint64_t *w)
{
    *r = (uintptr_t)renderer; *vk = (uintptr_t)vk_renderer; *w = (uintptr_t)window;
    return true;
}

bool ffplay_session_drop_renderer(uint64_t handle) { SDL_DestroyRenderer((void *)(uintptr_t)handle); return true; }
bool ffplay_session_drop_vulkan(uint64_t handle) { vk_renderer_destroy((void *)(uintptr_t)handle); return true; }
bool ffplay_session_drop_window(uint64_t handle) { SDL_DestroyWindow((void *)(uintptr_t)handle); return true; }

bool ffplay_session_uninit_options(void) { uninit_opts(); return true; }

#if !CONFIG_LIBVIVE_FFPLAY_PLAYBACK
/* The session can also be linked without the display/filter provider. Both
 * select the same checked filter-list destructor. */
bool vive_ffplay_filter_release_slot(uint64_t index) { av_freep(&vfilters_list[index]); return true; }
bool vive_ffplay_filter_release_list(void) { av_freep(&vfilters_list); return true; }
#endif

bool ffplay_session_release_filters(void)
{
#if CONFIG_LIBVIVE_FFPLAY_PLAYBACK
    return vive_play_filter_release((int64_t)nb_vfilters);
#else
    return vive_play_session_filter_cleanup((int64_t)nb_vfilters);
#endif
}

bool ffplay_session_free_option(uint64_t kind)
{
    const char **option[] = { &video_codec_name, &audio_codec_name, &subtitle_codec_name, &input_filename };
    av_freep(option[kind]);
    return true;
}

bool ffplay_session_close_network(void) { avformat_network_deinit(); return true; }
bool ffplay_session_status_on(void) { return show_status != 0; }
bool ffplay_session_newline(void) { printf("\n"); return true; }
bool ffplay_session_quit_sdl(void) { SDL_Quit(); return true; }
bool ffplay_session_finish_log(void) { av_log(NULL, AV_LOG_QUIET, "%s", ""); return true; }

static void stream_component_close(VideoState *is, int index)
{
    av_assert0(vive_play_session_component_close((uintptr_t)is, (int64_t)index));
}

static void do_exit(VideoState *is)
{
    av_assert0(vive_play_session_shutdown((uintptr_t)is));
    exit(0);
}
