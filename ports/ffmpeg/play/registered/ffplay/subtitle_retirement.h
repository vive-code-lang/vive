/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

typedef struct FFplaySubtitleRetirement {
    VideoState *is;
    Frame *frame;
    AVSubtitleRect *rect;
    uint8_t *pixels;
    int pitch;
} FFplaySubtitleRetirement;

bool vive_ffplay_retire_current(uint64_t state, uint64_t *uploaded, uint64_t *rectangles)
{
    FFplaySubtitleRetirement *r = (FFplaySubtitleRetirement *)(uintptr_t)state;
    FrameQueue *queue = &r->is->subpq;
    Frame *next;

    if (frame_queue_nb_remaining(queue) <= 0)
        return false;
    r->frame = frame_queue_peek(queue);
    next = frame_queue_nb_remaining(queue) > 1 ? frame_queue_peek_next(queue) : NULL;
    if (!subtitle_expired(r->is, r->frame, next))
        return false;
    *uploaded = r->frame->uploaded;
    *rectangles = r->frame->sub.num_rects;
    return true;
}

bool vive_ffplay_retire_lock(uint64_t state, uint64_t index)
{
    FFplaySubtitleRetirement *r = (FFplaySubtitleRetirement *)(uintptr_t)state;
    r->rect = r->frame->sub.rects[index];
    return SDL_LockTexture(r->is->sub_texture, (SDL_Rect *)r->rect, (void **)&r->pixels, &r->pitch) == 0;
}

bool vive_ffplay_retire_erase(uint64_t state)
{
    FFplaySubtitleRetirement *r = (FFplaySubtitleRetirement *)(uintptr_t)state;
    clear_subtitle_rect(r->pixels, r->pitch, r->rect);
    return true;
}

bool vive_ffplay_retire_unlock(uint64_t state)
{
    FFplaySubtitleRetirement *r = (FFplaySubtitleRetirement *)(uintptr_t)state;
    SDL_UnlockTexture(r->is->sub_texture);
    return true;
}

bool vive_ffplay_retire_advance(uint64_t state)
{
    FFplaySubtitleRetirement *r = (FFplaySubtitleRetirement *)(uintptr_t)state;
    frame_queue_next(&r->is->subpq);
    return true;
}
