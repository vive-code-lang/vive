/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DIALOGUENHANCE_H
#define VIVE_FFMPEG_DIALOGUENHANCE_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

#define VDE_PRECISION(bits) \
bool vde_sin##bits(uint64_t, uint64_t *); \
bool vde_hypot##bits(uint64_t, uint64_t, uint64_t *); \
bool vive_dialogue_window##bits(uint8_t *, size_t, uint64_t, uint64_t *); \
bool vive_dialogue_analysis##bits(const uint8_t *, size_t, const uint8_t *, size_t, \
                                 uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t); \
bool vive_dialogue_synthesis##bits(const uint8_t *, size_t, const uint8_t *, size_t, \
                                  uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t); \
bool vive_dialogue_spectrum##bits(const uint8_t *, size_t, const uint8_t *, size_t, \
                                 uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, \
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
VDE_PRECISION(32)
VDE_PRECISION(64)
#undef VDE_PRECISION

bool vde_dimensions(uint64_t, uint64_t, uint64_t);
bool vde_reserve_frame(uint64_t, uint64_t, uint64_t);
bool vde_window(uint64_t, uint64_t *);
bool vde_start_tx(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vde_free_window(uint64_t);
bool vde_free_frame(uint64_t, uint64_t);
bool vde_free_tx(uint64_t, uint64_t);
bool vde_new(uint64_t, uint64_t, uint64_t *);
bool vde_drop(uint64_t);
bool vde_analyse(uint64_t, uint64_t, uint64_t, uint64_t);
bool vde_transform(uint64_t, uint64_t);
bool vde_spectral(uint64_t);
bool vde_synthesize(uint64_t, uint64_t);
bool vde_properties(uint64_t, uint64_t);
bool vde_offer(uint64_t, uint64_t, uint64_t *);
bool vde_output_status(uint64_t, uint64_t *);
bool vde_stop_input(uint64_t, uint64_t);
bool vde_take(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vde_ack(uint64_t, uint64_t *, uint64_t *);
bool vde_publish(uint64_t, uint64_t, uint64_t);
bool vde_queued(uint64_t, uint64_t *);
bool vde_ready(uint64_t);
bool vde_wanted(uint64_t);
bool vde_request(uint64_t);
bool vive_dialogue_config(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dialogue_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dialogue_close(uint64_t);
#endif
