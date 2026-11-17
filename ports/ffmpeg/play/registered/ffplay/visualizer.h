/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

bool vive_ffplay_vis_clock_state(uint64_t view, uint64_t *pending, uint64_t *callback)
{
    *pending  = spectrum_column(view)->player->audio_write_buf_size;
    *callback = audio_callback_time;
    return true;
}

bool vive_ffplay_vis_elapsed(uint64_t view, uint64_t *now, uint64_t *callback, uint64_t *rate)
{
    *now = av_gettime_relative();
    *callback = audio_callback_time;
    *rate = spectrum_column(view)->player->audio_tgt.freq;
    return true;
}

bool vive_ffplay_vis_index(uint64_t view, uint64_t *index)
{
    *index = spectrum_column(view)->player->sample_array_index;
    return true;
}

bool vive_ffplay_vis_write_index(uint64_t cursor, uint64_t index)
{
    *(int *)(uintptr_t)cursor = index;
    return true;
}

bool vive_ffplay_vis_remember(uint64_t view, uint64_t index)
{
    spectrum_column(view)->player->last_i_start = index;
    return true;
}

bool vive_ffplay_vis_texture(uint64_t view)
{
    VideoState *s = spectrum_column(view)->player;
    return realloc_texture(&s->vis_texture, SDL_PIXELFORMAT_ARGB8888, s->width, s->height,
                           SDL_BLENDMODE_NONE, 1) >= 0;
}

bool vive_ffplay_vis_settings(uint64_t view, uint64_t *bits, uint64_t *x)
{
    VideoState *s = spectrum_column(view)->player;
    *bits = s->rdft_bits;
    *x = s->xpos;
    return true;
}

bool vive_ffplay_vis_set_x(uint64_t view, uint64_t x)
{
    spectrum_column(view)->player->xpos = x;
    return true;
}

bool vive_ffplay_vis_drop_transform(uint64_t view)
{
    av_tx_uninit(&spectrum_column(view)->player->rdft);
    return true;
}

bool vive_ffplay_vis_drop_input(uint64_t view)
{
    av_freep(&spectrum_column(view)->player->real_data);
    return true;
}

bool vive_ffplay_vis_drop_output(uint64_t view)
{
    av_freep(&spectrum_column(view)->player->rdft_data);
    return true;
}

bool vive_ffplay_vis_set_bits(uint64_t view, uint64_t bits)
{
    spectrum_column(view)->player->rdft_bits = bits;
    return true;
}

bool vive_ffplay_vis_allocate_input(uint64_t view, uint64_t count, uint64_t width)
{
    VideoState *s = spectrum_column(view)->player;
    s->real_data = av_malloc_array(count, width * sizeof(*s->real_data));
    return true;
}

bool vive_ffplay_vis_allocate_output(uint64_t view, uint64_t count, uint64_t width)
{
    VideoState *s = spectrum_column(view)->player;
    s->rdft_data = av_malloc_array(count, width * sizeof(*s->rdft_data));
    return true;
}

bool vive_ffplay_vis_init_transform(uint64_t view, uint64_t count)
{
    VideoState *s = spectrum_column(view)->player;
    const float scale = 1.0f;
    return av_tx_init(&s->rdft, &s->rdft_fn, AV_TX_FLOAT_RDFT, 0, count, &scale, 0) >= 0;
}

bool vive_ffplay_vis_has_buffers(uint64_t view)
{
    VideoState *s = spectrum_column(view)->player;
    return s->real_data && s->rdft_data && s->rdft;
}

bool vive_ffplay_vis_show_waves(uint64_t view)
{
    av_log(NULL, AV_LOG_ERROR, "Failed to allocate buffers for RDFT, switching to waves display\n");
    spectrum_column(view)->player->show_mode = SHOW_MODE_WAVES;
    return true;
}

bool vive_ffplay_vis_window_into(uint64_t view, uint64_t channel, uint64_t start,
                                uint64_t channels, uint64_t frequencies, uint64_t big)
{
    VideoState *s = spectrum_column(view)->player;
    size_t length = 2 * frequencies;
    float *input = s->real_data + channel * length;
    return vive_play_visualizer_window((const uint8_t *)s->sample_array, sizeof(s->sample_array),
                                       (uint8_t *)input, length * sizeof(*input),
                                       start, channels, frequencies, big);
}

bool vive_ffplay_vis_transform(uint64_t view, uint64_t channel, uint64_t frequencies)
{
    VideoState *s = spectrum_column(view)->player;
    AVComplexFloat *bins = s->rdft_data + channel * frequencies;
    float *input = s->real_data + channel * (2 * frequencies);
    s->rdft_fn(s->rdft, bins, input, sizeof(*input));
    return vive_play_visualizer_nyquist((uint8_t *)bins, (frequencies + 1) * sizeof(*bins), frequencies);
}

bool vive_ffplay_vis_column_planes(uint64_t view, uint64_t frequencies, uint64_t channels,
                                  uint64_t right_offset)
{
    FFplaySpectrumColumn *column = spectrum_column(view);
    VideoState *s = column->player;
    column->left = s->rdft_data;
    column->right = s->rdft_data + right_offset;
    column->frequencies = frequencies;
    column->channels = channels;
    column->rect = (SDL_Rect){ .x = s->xpos, .y = 0, .w = 1, .h = s->height };
    return true;
}
