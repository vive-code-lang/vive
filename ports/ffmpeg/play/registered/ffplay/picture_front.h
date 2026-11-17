/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

typedef struct FFplayPictureFront {
    VideoState *state;
    Frame *previous, *current;
} FFplayPictureFront;

bool vive_ffplay_front_available(uint64_t handle)
{
    FFplayPictureFront *front = (FFplayPictureFront *)(uintptr_t)handle;
    return frame_queue_nb_remaining(&front->state->pictq) != 0;
}

bool vive_ffplay_front_peek(uint64_t handle, uint64_t *current, uint64_t *active)
{
    FFplayPictureFront *front = (FFplayPictureFront *)(uintptr_t)handle;
    FrameQueue *queue = &front->state->pictq;
    front->previous = frame_queue_peek_last(queue);
    front->current = frame_queue_peek(queue);
    *current = (uint32_t)front->current->serial;
    *active = (uint32_t)front->state->videoq.serial;
    return true;
}

bool vive_ffplay_front_same_generation(uint64_t handle)
{
    FFplayPictureFront *front = (FFplayPictureFront *)(uintptr_t)handle;
    return front->previous->serial == front->current->serial;
}

bool vive_ffplay_front_advance(uint64_t handle)
{
    FFplayPictureFront *front = (FFplayPictureFront *)(uintptr_t)handle;
    frame_queue_next(&front->state->pictq);
    return true;
}

bool vive_ffplay_front_reset_timer(uint64_t handle)
{
    FFplayPictureFront *front = (FFplayPictureFront *)(uintptr_t)handle;
    front->state->frame_timer = av_gettime_relative() / 1000000.0;
    return true;
}

bool vive_ffplay_front_playing(uint64_t handle)
{
    FFplayPictureFront *front = (FFplayPictureFront *)(uintptr_t)handle;
    return !front->state->paused;
}

bool vive_ffplay_front_lock(uint64_t handle)
{
    FFplayPictureFront *front = (FFplayPictureFront *)(uintptr_t)handle;
    SDL_LockMutex(front->state->pictq.mutex);
    return true;
}

bool vive_ffplay_front_has_pts(uint64_t handle)
{
    FFplayPictureFront *front = (FFplayPictureFront *)(uintptr_t)handle;
    return !isnan(front->current->pts);
}

bool vive_ffplay_front_stamp(uint64_t handle)
{
    FFplayPictureFront *front = (FFplayPictureFront *)(uintptr_t)handle;
    update_video_pts(front->state, front->current->pts, front->current->serial);
    return true;
}

bool vive_ffplay_front_unlock(uint64_t handle)
{
    FFplayPictureFront *front = (FFplayPictureFront *)(uintptr_t)handle;
    SDL_UnlockMutex(front->state->pictq.mutex);
    return true;
}

bool vive_ffplay_front_force(uint64_t handle)
{
    FFplayPictureFront *front = (FFplayPictureFront *)(uintptr_t)handle;
    front->state->force_refresh = 1;
    return true;
}
