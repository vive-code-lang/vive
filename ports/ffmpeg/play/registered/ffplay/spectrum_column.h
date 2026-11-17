/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

typedef struct FFplaySpectrumColumn {
    VideoState *player;
    const AVComplexFloat *left;
    const AVComplexFloat *right;
    int frequencies;
    int channels;
    SDL_Rect rect;
    void *pixels;
    int pitch;
} FFplaySpectrumColumn;

static FFplaySpectrumColumn *spectrum_column(uint64_t id)
{
    return (FFplaySpectrumColumn *)(uintptr_t)id;
}

bool vive_ffplay_spectrum_lock(uint64_t id)
{
    FFplaySpectrumColumn *column = spectrum_column(id);
    return SDL_LockTexture(column->player->vis_texture, &column->rect,
                           &column->pixels, &column->pitch) == 0;
}

bool vive_ffplay_spectrum_paint(uint64_t id)
{
    FFplaySpectrumColumn *column = spectrum_column(id);
    int height = column->rect.h;
    int64_t pitch = (int64_t)(column->pitch >> 2) * 4;
    int64_t delta = height ? (height - 1) * pitch : 0;
    size_t distance = delta < 0 ? -delta : delta;
    size_t span = height ? distance + sizeof(uint32_t) : 0;
    uint8_t *pixels = column->pixels;
    if (delta < 0)
        pixels += delta;
    size_t bins = (size_t)height * sizeof(AVComplexFloat);
    return vive_play_spectrum_column((const uint8_t *)column->left, bins,
                                     (const uint8_t *)column->right, bins, pixels, span, height,
                                     delta < 0 ? 0 : distance, -pitch, column->frequencies,
                                     column->channels, HAVE_BIGENDIAN);
}

bool vive_ffplay_spectrum_unlock(uint64_t id)
{
    SDL_UnlockTexture(spectrum_column(id)->player->vis_texture);
    return true;
}

bool vive_ffplay_spectrum_present(uint64_t id)
{
    SDL_RenderCopy(renderer, spectrum_column(id)->player->vis_texture, NULL, NULL);
    return true;
}

bool vive_ffplay_spectrum_running(uint64_t id)
{
    return !spectrum_column(id)->player->paused;
}

bool vive_ffplay_spectrum_advance(uint64_t id)
{
    spectrum_column(id)->player->xpos++;
    return true;
}
