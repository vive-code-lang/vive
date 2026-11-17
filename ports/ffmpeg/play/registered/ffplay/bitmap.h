/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

typedef struct BitmapUpload {
    VideoState *is;
    Frame *sp;
    AVSubtitleRect *rect;
    uint8_t *pixels[4];
    int pitch[4];
} BitmapUpload;

static BitmapUpload *bitmap_upload(uint64_t state)
{
    return (BitmapUpload *)(uintptr_t)state;
}

bool vive_ffplay_bitmap_canvas(uint64_t state, uint64_t width, uint64_t height)
{
    Frame *sp = bitmap_upload(state)->sp;
    sp->width  = (int)width;
    sp->height = (int)height;
    return true;
}

bool vive_ffplay_bitmap_alloc(uint64_t state)
{
    BitmapUpload *u = bitmap_upload(state);
    return realloc_texture(&u->is->sub_texture, SDL_PIXELFORMAT_ARGB8888,
                           u->sp->width, u->sp->height, SDL_BLENDMODE_BLEND, 1) >= 0;
}

bool vive_ffplay_bitmap_count(uint64_t state, uint64_t *size)
{
    *size = bitmap_upload(state)->sp->sub.num_rects;
    return true;
}

bool vive_ffplay_bitmap_clip(uint64_t state, uint64_t index)
{
    BitmapUpload *u = bitmap_upload(state);
    Frame *sp = u->sp;
    AVSubtitleRect *r = u->rect = sp->sub.rects[index];
    clip_subtitle_rect(r, sp->width, sp->height);
    return true;
}

bool vive_ffplay_bitmap_cache(uint64_t state)
{
    BitmapUpload *u = bitmap_upload(state);
    AVSubtitleRect *r = u->rect;
    u->is->sub_convert_ctx = sws_getCachedContext(u->is->sub_convert_ctx,
        r->w, r->h, AV_PIX_FMT_PAL8, r->w, r->h, AV_PIX_FMT_BGRA,
        0, NULL, NULL, NULL);
    return u->is->sub_convert_ctx != NULL;
}

bool vive_ffplay_bitmap_error(void)
{
    av_log(NULL, AV_LOG_FATAL, "Cannot initialize the conversion context\n");
    return true;
}

bool vive_ffplay_bitmap_lock(uint64_t state)
{
    BitmapUpload *u = bitmap_upload(state);
    return SDL_LockTexture(u->is->sub_texture, (SDL_Rect *)u->rect,
                           (void **)u->pixels, u->pitch) == 0;
}

bool vive_ffplay_bitmap_scale(uint64_t state)
{
    BitmapUpload *u = bitmap_upload(state);
    AVSubtitleRect *r = u->rect;
    sws_scale(u->is->sub_convert_ctx, (const uint8_t * const *)r->data,
              r->linesize, 0, r->h, u->pixels, u->pitch);
    return true;
}

bool vive_ffplay_bitmap_unlock(uint64_t state)
{
    SDL_UnlockTexture(bitmap_upload(state)->is->sub_texture);
    return true;
}

bool vive_ffplay_bitmap_uploaded(uint64_t state)
{
    bitmap_upload(state)->sp->uploaded = 1;
    return true;
}

bool vive_ffplay_bitmap_copy(uint64_t state)
{
    VideoState *is = (VideoState *)(uintptr_t)state;
    SDL_RenderCopy(renderer, is->sub_texture, NULL, &is->render_params.target_rect);
    return true;
}
