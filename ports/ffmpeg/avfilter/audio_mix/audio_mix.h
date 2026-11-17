/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AUDIO_MIX_H
#define VIVE_FFMPEG_AUDIO_MIX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_amultiply_row(const uint8_t *, size_t, const uint8_t *, size_t,
                        uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_amultiply_profile(uint64_t native, uint64_t features, uint64_t width, uint64_t *profile);
bool vive_amultiply_activate(uint64_t, uint64_t, uint64_t *);
bool vml_output_status(uint64_t, uint64_t *);
bool vml_stop(uint64_t, uint64_t, uint64_t);
bool vml_state(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vml_available(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vml_consume(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vml_shape(uint64_t, uint64_t *, uint64_t *);
bool vml_new(uint64_t, uint64_t);
bool vml_channel(uint64_t, uint64_t);
bool vml_release(uint64_t, uint64_t);
bool vml_discard(uint64_t);
bool vml_deliver(uint64_t, uint64_t *);
bool vml_ack(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vml_publish(uint64_t, uint64_t, uint64_t);
bool vml_wanted(uint64_t, uint64_t *);
bool vml_request(uint64_t, uint64_t);
#endif
