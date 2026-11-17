/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_SESSION_H
#define VIVE_FFPLAY_SESSION_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_play_component_open(uint64_t job, uint64_t index, uint64_t *status);
bool vive_play_session_component_close(uint64_t state, uint64_t index);
bool vive_play_session_open(uint64_t filename, uint64_t format, uint64_t present,
                            const uint8_t *background, size_t size, uint64_t *state);
bool vive_play_session_shutdown(uint64_t state);
bool vive_play_session_filter_cleanup(uint64_t count);
bool vive_play_session_volume(uint64_t input, uint64_t limit, uint64_t *scaled, uint64_t *warning);
#endif
