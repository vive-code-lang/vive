/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise the private visualization callbacks of the configured FFplay.
   The SDL software renderer and AVTX both execute their ordinary workloads. */
#include "config.h"
#include "libavutil/mem.h"
#include "libavutil/time.h"
#include "libavutil/tx.h"
#include <SDL.h>
#include <fenv.h>

static int64_t fixed_now;
static int deny_transform, deny_texture, deny_lock, denied_allocation, allocations;
#define av_gettime_relative() fixed_now
#define av_tx_init(...) (deny_transform ? AVERROR(ENOMEM) : av_tx_init(__VA_ARGS__))
#define av_malloc_array(...) (++allocations == denied_allocation ? NULL : av_malloc_array(__VA_ARGS__))
#define SDL_CreateTexture(...) (deny_texture ? NULL : SDL_CreateTexture(__VA_ARGS__))
/* The full-texture lock clears a new texture. The column lock paints the graph. */
static int column_lock_denied(const SDL_Rect *rect) { return rect && deny_lock; }
#define SDL_LockTexture(tex, rect, ...) (column_lock_denied(rect) ? -1 : SDL_LockTexture(tex, rect, __VA_ARGS__))
int ffplay_original_main(int, char **);
#define main ffplay_original_main
#include "fftools/ffplay.c"
#undef main
#undef av_gettime_relative
#undef av_tx_init
#undef av_malloc_array
#undef SDL_CreateTexture
#undef SDL_LockTexture

enum { SCREEN_WIDTH = 98, SCREEN_HEIGHT = 91 };

static void record(const void *data, size_t size)
{
    if (fwrite(data, 1, size, stdout) != size)
        abort();
}

static void observe(VideoState *s, unsigned frame)
{
    uint8_t image[SCREEN_HEIGHT][SCREEN_WIDTH * 4];
    SDL_SetRenderDrawColor(renderer, frame * 3, frame * 7, 11, 255);
    SDL_RenderClear(renderer);
    video_audio_display(s);

    uint32_t state[] = {frame, s->last_i_start, s->xpos, s->rdft_bits, s->show_mode};
    record(state, sizeof(state));
    if (s->show_mode == SHOW_MODE_RDFT && !deny_texture) {
        size_t planes = FFMIN(s->audio_tgt.ch_layout.nb_channels, 2);
        size_t bins = (size_t)1 << (s->rdft_bits - 1);
        record(s->real_data, planes * 2 * bins * sizeof(*s->real_data));
        record(s->rdft_data, planes * bins * sizeof(*s->rdft_data));
    }
    if (SDL_RenderReadPixels(renderer, NULL, SDL_PIXELFORMAT_ARGB8888, image, sizeof(image[0])))
        abort();
    record(image, sizeof(image));
}

static void feed_audio(VideoState *s)
{
    size_t count = 2 * SAMPLE_ARRAY_SIZE + 47;
    int16_t *audio = av_malloc_array(count, sizeof(*audio));
    uint32_t random = 48151623;
    for (size_t i = 0; i < count; ++i) {
        random = random * 1664525 + 1013904223;
        audio[i] = (int16_t)(random >> 16);
    }
    s->sample_array_index = SAMPLE_ARRAY_SIZE - 4;
    int lengths[] = {7 * sizeof(*audio) + 1, count * sizeof(*audio)};
    for (size_t i = 0; i < FF_ARRAY_ELEMS(lengths); ++i) {
        update_sample_display(s, audio, lengths[i]);
        record(&s->sample_array_index, sizeof(s->sample_array_index));
        record(s->sample_array, sizeof(s->sample_array));
    }
    av_free(audio);
}

static void display_frames(VideoState *s)
{
    const int heights[] = {1, 2, 17, 20, 31, 32, 33, 47, 64, 65};
    const int channels[] = {1, 2, 3, 6};
    const int rounding[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    unsigned frame = 0;
    for (size_t i = 0; i < FF_ARRAY_ELEMS(rounding); ++i) {
        if (fesetround(rounding[i]))
            abort();
        for (size_t j = 0; j < FF_ARRAY_ELEMS(heights); ++j) {
            s->height = heights[j];
            s->width = 35 + j % 7;
            s->xleft = (int)(j % 3) - 1;
            s->ytop = j % 5;
            s->audio_tgt.ch_layout.nb_channels = channels[j % 4];
            s->audio_tgt.freq = j % 2 ? 48000 : 44100;
            s->audio_write_buf_size = 1024 + 91 * j;
            audio_callback_time = j % 3 ? 1760000 : 0;
            fixed_now = 1760000 + (j % 2 ? -19389 : 2675);
            s->sample_array_index = (j * 311 + 79) % SAMPLE_ARRAY_SIZE;
            s->show_mode = SHOW_MODE_WAVES;
            s->paused = 0;
            observe(s, frame++);
            s->paused = 1;
            s->sample_array_index = 9823;
            observe(s, frame++);
            s->show_mode = SHOW_MODE_RDFT;
            s->paused = 0;
            s->xpos = j % 2 ? s->width : s->width - 1;
            observe(s, frame++);
            s->paused = 1;
            observe(s, frame++);
        }
    }
    s->paused = 0;
    s->width = 44;
    s->height = 20;
    s->xpos = 55;
    s->show_mode = SHOW_MODE_RDFT;
    deny_texture = 1;
    observe(s, frame++);
    deny_texture = 0;
    deny_transform = 1;
    observe(s, frame++);
    deny_transform = 0;
    s->height = 65;
    s->show_mode = SHOW_MODE_RDFT;
    deny_lock = 1;
    observe(s, frame++);
    s->paused = 1;
    observe(s, frame);
    deny_lock = 0;
}

#if defined(CONFIG_LIBVIVE_FFPLAY_PLAYBACK) && CONFIG_LIBVIVE_FFPLAY_PLAYBACK
static void check_allocations(VideoState *s)
{
    for (int failed = 1; failed <= 2; ++failed) {
        s->height = 20;
        s->xpos = 349;
        s->show_mode = SHOW_MODE_RDFT;
        s->paused = failed == 2;
        allocations = 0;
        denied_allocation = failed;
        video_audio_display(s);
        if (allocations != 2 || s->show_mode != SHOW_MODE_WAVES || s->rdft ||
            s->rdft_data || s->real_data || s->xpos != !s->paused)
            abort();
        denied_allocation = 0;
        s->show_mode = SHOW_MODE_RDFT;
        video_audio_display(s);
        if (s->show_mode != SHOW_MODE_WAVES)
            abort();
        s->height = 65;
        s->show_mode = SHOW_MODE_RDFT;
        video_audio_display(s);
        if (s->show_mode != SHOW_MODE_RDFT || !s->rdft || !s->rdft_data || !s->real_data)
            abort();
    }
}

static void check_byte_order(void)
{
    const uint8_t le[] = {1,0, 255,127, 0,128, 255,255, 42,0, 212,254};
    const uint8_t be[] = {0,1, 127,255, 128,0, 255,255, 0,42, 254,212};
    uint8_t little[32], big[32];
    if (!vive_play_visualizer_window(le, sizeof(le), little, sizeof(little), 4, 3, 4, 0) ||
        !vive_play_visualizer_window(be, sizeof(be), big, sizeof(big), 4, 3, 4, 1))
        abort();
    for (size_t i = 0; i < sizeof(little); ++i)
        if (little[i] != big[(i / 4) * 4 + 3 - i % 4])
            abort();
}
#endif

int main(void)
{
    if (SDL_Init(SDL_INIT_VIDEO))
        return 1;
    SDL_Surface *surface = SDL_CreateRGBSurfaceWithFormat(0, SCREEN_WIDTH, SCREEN_HEIGHT, 32,
                                                         SDL_PIXELFORMAT_ARGB8888);
    renderer = SDL_CreateSoftwareRenderer(surface);
    if (!renderer)
        return 1;
    VideoState *s = av_mallocz(sizeof(*s));
    feed_audio(s);
    display_frames(s);
#if defined(CONFIG_LIBVIVE_FFPLAY_PLAYBACK) && CONFIG_LIBVIVE_FFPLAY_PLAYBACK
    check_allocations(s);
    check_byte_order();
#endif
    SDL_DestroyTexture(s->vis_texture);
    av_tx_uninit(&s->rdft);
    av_freep(&s->rdft_data);
    av_freep(&s->real_data);
    av_free(s);
    SDL_DestroyRenderer(renderer);
    SDL_FreeSurface(surface);
    SDL_Quit();
    return 0;
}
