/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_IIR_H
#define VIVE_FFMPEG_IIR_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include "sample_api.h"
#include "response_api.h"
#include "decompose_api.h"

bool vive_iir_bilinear(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_iir_coordinates(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_iir_deliver(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_iir_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_iir_options(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_iir_render(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_iir_scale(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_iir_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_iir_unstable(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_iir_values(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool vai_bilinear(uint64_t, uint64_t);
bool vai_channels(uint64_t, uint64_t);
bool vai_clips(uint64_t, uint64_t, uint64_t);
bool vai_coordinates(uint64_t, uint64_t, uint64_t, uint64_t);
bool vai_execute(uint64_t, uint64_t, uint64_t);
bool vai_expand(uint64_t, uint64_t, uint64_t *);
bool vai_factor(uint64_t, uint64_t, uint64_t *);
bool vai_fill(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vai_free(uint64_t);
bool vai_gain(uint64_t, uint64_t, uint64_t);
bool vai_invalid(uint64_t, uint64_t, uint64_t, uint64_t);
bool vai_message(uint64_t, uint64_t);
bool vai_options(uint64_t, uint64_t, uint64_t *);
bool vai_output(uint64_t, uint64_t, uint64_t *);
bool vai_parallel(uint64_t, uint64_t, uint64_t *);
bool vai_render(uint64_t, uint64_t, uint64_t);
bool vai_response(uint64_t);
bool vai_scale(uint64_t, uint64_t);
bool vai_scan(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vai_send(uint64_t, uint64_t, uint64_t *);
bool vai_send_audio(uint64_t, uint64_t, uint64_t *);
bool vai_send_image(uint64_t, uint64_t, uint64_t *);
bool vai_set_digital(uint64_t);
bool vai_sizes(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vai_stability(uint64_t, uint64_t);
bool vai_storage(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vai_take_clips(uint64_t, uint64_t, uint64_t *);
bool vai_times(uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
