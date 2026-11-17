/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "libavutil/avassert.h"
#include <vive_ffplay_application.h>
#include <ffplay_application_abi.h>

typedef struct FFplayApplication { int argc; char **argv; AVDictionary *params; } FFplayApplication;
static FFplayApplication *application(uint64_t address) { return (void *)(uintptr_t)address; }

bool ffplay_app_loader(void) { init_dynload(); return true; }
bool ffplay_app_log_setup(uint64_t handle)
{
    FFplayApplication *a = application(handle);
    av_log_set_flags(AV_LOG_SKIP_REPEATED);
    parse_loglevel(a->argc, a->argv, options);
    return true;
}
bool ffplay_app_register_devices(void)
{
#if CONFIG_AVDEVICE
    avdevice_register_all();
#endif
    return true;
}
bool ffplay_app_network(void) { avformat_network_init(); return true; }
bool ffplay_app_signals(void) { signal(SIGINT, sigterm_handler); signal(SIGTERM, sigterm_handler); return true; }
bool ffplay_app_banner(uint64_t handle)
{
    FFplayApplication *a = application(handle);
    show_banner(a->argc, a->argv, options);
    return true;
}
bool ffplay_app_options(uint64_t handle, uint64_t *status)
{
    FFplayApplication *a = application(handle);
    *status = (int64_t)parse_options(NULL, a->argc, a->argv, options, opt_input_file);
    return true;
}
bool ffplay_app_has_input(void) { return input_filename != NULL; }
bool ffplay_app_missing_input(void)
{
    show_usage();
    av_log(NULL, AV_LOG_FATAL, "An input file must be specified\n");
    av_log(NULL, AV_LOG_FATAL, "Use -h to get full help or, even better, run 'man %s'\n", program_name);
    return true;
}
bool ffplay_app_settings(uint64_t *nodisplay, uint64_t *noaudio, uint64_t *video, uint64_t *audio, uint64_t *timer)
{
    *nodisplay = display_disable; *noaudio = audio_disable;
    *video = SDL_INIT_VIDEO; *audio = SDL_INIT_AUDIO; *timer = SDL_INIT_TIMER;
    return true;
}
bool ffplay_app_disable_video(void) { video_disable = 1; return true; }
bool ffplay_app_alsa_buffer_set(void) { return SDL_getenv("SDL_AUDIO_ALSA_SET_BUFFER_SIZE") != NULL; }
bool ffplay_app_alsa_buffer(void) { SDL_setenv("SDL_AUDIO_ALSA_SET_BUFFER_SIZE", "1", 1); return true; }
bool ffplay_app_init(uint64_t flags) { return SDL_Init((Uint32)flags) == 0; }
bool ffplay_app_init_failed(void)
{
    av_log(NULL, AV_LOG_FATAL, "Could not initialize SDL - %s\n", SDL_GetError());
    av_log(NULL, AV_LOG_FATAL, "(Did you set the DISPLAY variable?)\n");
    return true;
}
bool ffplay_app_event_mask(void)
{
    SDL_EventState(SDL_SYSWMEVENT, SDL_IGNORE);
    SDL_EventState(SDL_USEREVENT, SDL_IGNORE);
    return true;
}
bool ffplay_app_window_settings(uint64_t *on_top, uint64_t *border, uint64_t *hidden, uint64_t *top,
                                uint64_t *edge, uint64_t *resizable, uint64_t *vk)
{
    *on_top = alwaysontop; *border = borderless; *hidden = SDL_WINDOW_HIDDEN;
    *edge = SDL_WINDOW_BORDERLESS; *resizable = SDL_WINDOW_RESIZABLE;
#if SDL_VERSION_ATLEAST(2,0,5)
    *top = SDL_WINDOW_ALWAYS_ON_TOP;
#else
    *top = 0;
#endif
#if SDL_VERSION_ATLEAST(2,0,6)
    *vk = SDL_WINDOW_VULKAN;
#else
    *vk = 0;
#endif
    return true;
}
bool ffplay_app_unsupported_top(void)
{
    av_log(NULL, AV_LOG_WARNING, "Your SDL version doesn't support SDL_WINDOW_ALWAYS_ON_TOP. Feature will be inactive.\n");
    return true;
}
bool ffplay_app_compositor_hint(void)
{
#ifdef SDL_HINT_VIDEO_X11_NET_WM_BYPASS_COMPOSITOR
    SDL_SetHint(SDL_HINT_VIDEO_X11_NET_WM_BYPASS_COMPOSITOR, "0");
#endif
    return true;
}
bool ffplay_app_renderer_options(uint64_t *hardware, uint64_t *vk)
{
    *hardware = hwaccel != NULL; *vk = enable_vulkan;
    return true;
}
bool ffplay_app_auto_vulkan(void)
{
    av_log(NULL, AV_LOG_INFO, "Enable vulkan renderer to support hwaccel %s\n", hwaccel);
    enable_vulkan = 1;
    return true;
}
bool ffplay_app_get_vulkan(void) { return (vk_renderer = vk_get_renderer()) != NULL; }
bool ffplay_app_fallback_sdl(void)
{
    av_log(NULL, AV_LOG_WARNING, "Doesn't support vulkan renderer, fallback to SDL renderer\n");
    enable_vulkan = 0;
    return true;
}
bool ffplay_app_open_window(uint64_t flags)
{
    window = SDL_CreateWindow(program_name, SDL_WINDOWPOS_UNDEFINED, SDL_WINDOWPOS_UNDEFINED,
                              default_width, default_height, (Uint32)flags);
    return true;
}
bool ffplay_app_set_scale_quality(void) { SDL_SetHint(SDL_HINT_RENDER_SCALE_QUALITY, "linear"); return true; }
bool ffplay_app_have_window(void) { return window != NULL; }
bool ffplay_app_window_failed(void) { av_log(NULL, AV_LOG_FATAL, "Failed to create window: %s", SDL_GetError()); return true; }
bool ffplay_app_have_vulkan(void) { return vk_renderer != NULL; }
bool ffplay_app_has_params(void) { return vulkan_params != NULL; }
bool ffplay_app_parse_params(uint64_t handle, uint64_t *status)
{
    *status = (int64_t)av_dict_parse_string(&application(handle)->params, vulkan_params, "=", ":", 0);
    return true;
}
bool ffplay_app_params_failed(void) { av_log(NULL, AV_LOG_FATAL, "Failed to parse, %s\n", vulkan_params); return true; }
bool ffplay_app_create_vulkan(uint64_t handle, uint64_t *status)
{
    *status = (int64_t)vk_renderer_create(vk_renderer, window, application(handle)->params);
    return true;
}
bool ffplay_app_free_params(uint64_t handle) { av_dict_free(&application(handle)->params); return true; }
bool ffplay_app_vulkan_failed(uint64_t status)
{
    av_log(NULL, AV_LOG_FATAL, "Failed to create vulkan renderer, %s\n", av_err2str((int)status));
    return true;
}
bool ffplay_app_create_sdl(uint64_t accelerated)
{
    renderer = SDL_CreateRenderer(window, -1, accelerated ? SDL_RENDERER_ACCELERATED | SDL_RENDERER_PRESENTVSYNC : 0);
    return renderer != NULL;
}
bool ffplay_app_acceleration_failed(void)
{
    av_log(NULL, AV_LOG_WARNING, "Failed to initialize a hardware accelerated renderer: %s\n", SDL_GetError());
    return true;
}
bool ffplay_app_renderer_info(void) { return SDL_GetRendererInfo(renderer, &renderer_info) == 0; }
bool ffplay_app_report_renderer(void) { av_log(NULL, AV_LOG_VERBOSE, "Initialized %s renderer.\n", renderer_info.name); return true; }
bool ffplay_app_texture_formats(uint64_t *count) { *count = renderer_info.num_texture_formats; return true; }
bool ffplay_app_renderer_failed(void)
{
    av_log(NULL, AV_LOG_FATAL, "Failed to create window or renderer: %s", SDL_GetError());
    return true;
}
bool ffplay_app_open_source(uint64_t *out) { *out = (uintptr_t)stream_open(input_filename, file_iformat); return true; }
bool ffplay_app_source_failed(void) { av_log(NULL, AV_LOG_FATAL, "Failed to initialize VideoState!\n"); return true; }
bool ffplay_app_shutdown(void) { do_exit(NULL); return true; }
bool ffplay_app_dispatch(uint64_t state) { event_loop((void *)(uintptr_t)state); return true; }

int main(int argc, char **argv)
{
    FFplayApplication app = { .argc = argc, .argv = argv };
    uint64_t status;
    av_assert0(vive_play_app_run((uintptr_t)&app, (int64_t)AVERROR_EXIT, &status));
    return (int)status;
}
