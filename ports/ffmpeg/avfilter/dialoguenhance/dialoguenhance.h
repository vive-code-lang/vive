/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DIALOGUENHANCE_H
#define VIVE_FFMPEG_DIALOGUENHANCE_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

#define VDE_PRECISION(bits) \
bool ff_vive_dialoguenhance_sin##bits(uint64_t, uint64_t *); \
bool ff_vive_dialoguenhance_hypot##bits(uint64_t, uint64_t, uint64_t *); \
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

bool ff_vive_dialoguenhance_dimensions(uint64_t, uint64_t, uint64_t);
bool ff_vive_dialoguenhance_reserve_frame(uint64_t, uint64_t, uint64_t);
bool ff_vive_dialoguenhance_window(uint64_t, uint64_t *);
bool ff_vive_dialoguenhance_start_tx(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_dialoguenhance_free_window(uint64_t);
bool ff_vive_dialoguenhance_free_frame(uint64_t, uint64_t);
bool ff_vive_dialoguenhance_free_tx(uint64_t, uint64_t);
bool ff_vive_dialoguenhance_new(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dialoguenhance_drop(uint64_t);
bool ff_vive_dialoguenhance_analyse(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_dialoguenhance_transform(uint64_t, uint64_t);
bool ff_vive_dialoguenhance_spectral(uint64_t);
bool ff_vive_dialoguenhance_synthesize(uint64_t, uint64_t);
bool ff_vive_dialoguenhance_properties(uint64_t, uint64_t);
bool ff_vive_dialoguenhance_offer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dialoguenhance_output_status(uint64_t, uint64_t *);
bool ff_vive_dialoguenhance_stop_input(uint64_t, uint64_t);
bool ff_vive_dialoguenhance_take(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dialoguenhance_ack(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dialoguenhance_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_dialoguenhance_queued(uint64_t, uint64_t *);
bool ff_vive_dialoguenhance_ready(uint64_t);
bool ff_vive_dialoguenhance_wanted(uint64_t);
bool ff_vive_dialoguenhance_request(uint64_t);
bool vive_dialogue_config(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dialogue_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dialogue_close(uint64_t);
#endif
