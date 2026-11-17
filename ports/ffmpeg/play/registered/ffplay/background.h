/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

bool vive_ffplay_bg_blend(uint64_t state, uint64_t *value)
{
    VideoState *is = (VideoState *)(uintptr_t)state;
    SDL_BlendMode mode;
    if (SDL_GetTextureBlendMode(is->vid_texture, &mode) != 0)
        return false;
    *value = mode;
    return true;
}

bool vive_ffplay_bg_type(uint64_t state, uint64_t *kind)
{
    const VideoState *is = (VideoState *)(uintptr_t)state;
    *kind = is->render_params.video_background_type;
    return true;
}

bool vive_ffplay_bg_rect(uint64_t state, uint64_t *x, uint64_t *y,
                         uint64_t *width, uint64_t *height)
{
    const VideoState *is = (VideoState *)(uintptr_t)state;
    const SDL_Rect *rect = &is->render_params.target_rect;
    *x = (int64_t)rect->x;
    *y = (int64_t)rect->y;
    *width = (int64_t)rect->w;
    *height = (int64_t)rect->h;
    return true;
}

bool vive_ffplay_bg_color(uint64_t r, uint64_t g, uint64_t b, uint64_t a)
{
    SDL_SetRenderDrawColor(renderer, r, g, b, a);
    return true;
}

bool vive_ffplay_bg_fill(uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    fill_rectangle((int)x, (int)y, (int)w, (int)h);
    return true;
}

bool vive_ffplay_bg_disable(uint64_t state)
{
    VideoState *is = (VideoState *)(uintptr_t)state;
    SDL_SetTextureBlendMode(is->vid_texture, SDL_BLENDMODE_NONE);
    return true;
}
