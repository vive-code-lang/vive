/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

static VideoState *screen_state(uint64_t state)
{
    return (VideoState *)(uintptr_t)state;
}

bool vive_ffplay_screen_default_title(void)
{
    window_title = input_filename;
    return true;
}

bool vive_ffplay_screen_title(void)
{
    SDL_SetWindowTitle(window, window_title);
    return true;
}

bool vive_ffplay_screen_size(uint64_t width, uint64_t height)
{
    SDL_SetWindowSize(window, (int)width, (int)height);
    return true;
}

bool vive_ffplay_screen_position(void)
{
    SDL_SetWindowPosition(window, screen_left, screen_top);
    return true;
}

bool vive_ffplay_screen_full(void)
{
    return is_full_screen;
}

bool vive_ffplay_screen_enter_full(void)
{
    SDL_SetWindowFullscreen(window, SDL_WINDOW_FULLSCREEN_DESKTOP);
    return true;
}

bool vive_ffplay_screen_show(void)
{
    SDL_ShowWindow(window);
    return true;
}

bool vive_ffplay_screen_publish(uint64_t state, uint64_t width, uint64_t height)
{
    VideoState *is = screen_state(state);
    is->width  = (int)width;
    is->height = (int)height;
    return true;
}

bool vive_ffplay_screen_open(uint64_t state)
{
    video_open(screen_state(state));
    return true;
}

bool vive_ffplay_screen_clear(void)
{
    SDL_SetRenderDrawColor(renderer, 0, 0, 0, 255);
    SDL_RenderClear(renderer);
    return true;
}

bool vive_ffplay_screen_has_audio(uint64_t state)
{
    return screen_state(state)->audio_st != NULL;
}

bool vive_ffplay_screen_video_mode(uint64_t state)
{
    return screen_state(state)->show_mode == SHOW_MODE_VIDEO;
}

bool vive_ffplay_screen_has_video(uint64_t state)
{
    return screen_state(state)->video_st != NULL;
}

bool vive_ffplay_screen_audio(uint64_t state)
{
    video_audio_display(screen_state(state));
    return true;
}

bool vive_ffplay_screen_image(uint64_t state)
{
    video_image_display(screen_state(state));
    return true;
}

bool vive_ffplay_screen_present(void)
{
    SDL_RenderPresent(renderer);
    return true;
}
