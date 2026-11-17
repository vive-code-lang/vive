/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

typedef struct ColorDisplay {
    VideoState *state;
    Frame *picture;
    SDL_Rect *rect;
} ColorDisplay;

static ColorDisplay *color_display(uint64_t display)
{
    return (ColorDisplay *)(uintptr_t)display;
}

bool vive_ffplay_yuv_select(uint64_t display)
{
    set_sdl_yuv_conversion_mode(color_display(display)->picture->frame);
    return true;
}

bool vive_ffplay_yuv_upload(uint64_t display)
{
    ColorDisplay *v = color_display(display);
    return upload_texture(&v->state->vid_texture, v->picture->frame) >= 0;
}

bool vive_ffplay_yuv_published(uint64_t display)
{
    Frame *vp = color_display(display)->picture;
    vp->uploaded = 1;
    vp->flip_v = vp->frame->linesize[0] < 0;
    return true;
}

bool vive_ffplay_yuv_background(uint64_t display)
{
    draw_video_background(color_display(display)->state);
    return true;
}

bool vive_ffplay_yuv_render(uint64_t display)
{
    ColorDisplay *v = color_display(display);
    SDL_RenderCopyEx(renderer, v->state->vid_texture, NULL, v->rect, 0, NULL,
                     v->picture->flip_v ? SDL_FLIP_VERTICAL : SDL_FLIP_NONE);
    return true;
}

bool vive_ffplay_yuv_reset(uint64_t display)
{
    set_sdl_yuv_conversion_mode(NULL);
    return true;
}
