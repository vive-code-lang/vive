/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_APPLICATION_H
#define VIVE_FFPLAY_APPLICATION_H
#include <stdbool.h>
#include <stdint.h>
bool vive_play_help_usage(void);
bool vive_play_help_default(void);
bool vive_play_app_run(uint64_t app, uint64_t exit_request, uint64_t *result);
bool vive_play_app_sdl_flags(uint64_t nodisplay, uint64_t noaudio, uint64_t video, uint64_t audio, uint64_t timer, uint64_t *bits);
#endif
