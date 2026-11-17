/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIR_CONVOLUTION_H
#define VIVE_FIR_CONVOLUTION_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include "afir_kernels_api.h"
#include "afir_segments_api.h"

bool vive_afir_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_afir_close(uint64_t, uint64_t);
bool vive_afir_command(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_afir_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_afir_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_afir_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_afir_ramp_f32(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_afir_ramp_f64(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);

bool vafir_ack(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vafir_ask(uint64_t, uint64_t);
bool vafir_attach_impulse(uint64_t, uint64_t, uint64_t *);
bool vafir_attach_primary(uint64_t, uint64_t, uint64_t *);
bool vafir_available(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vafir_begin(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vafir_block_sizes(uint64_t, uint64_t, uint64_t);
bool vafir_channel_arrays(uint64_t, uint64_t);
bool vafir_clear(uint64_t);
bool vafir_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vafir_convert(uint64_t, uint64_t, uint64_t *);
bool vafir_current(uint64_t, uint64_t);
bool vafir_end(uint64_t, uint64_t, uint64_t);
bool vafir_execute(uint64_t, uint64_t, uint64_t);
bool vafir_fade_buffer(uint64_t, uint64_t, uint64_t, uint64_t);
bool vafir_fill_ramp(uint64_t, uint64_t, uint64_t);
bool vafir_frame(uint64_t, uint64_t, uint64_t *);
bool vafir_free(uint64_t);
bool vafir_impulse_pad(uint64_t, uint64_t, uint64_t *);
bool vafir_ir_state(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vafir_main_pad(uint64_t, uint64_t *);
bool vafir_mark_ir_end(uint64_t, uint64_t);
bool vafir_mono_layout(uint64_t, uint64_t *);
bool vafir_option(uint64_t, uint64_t *, uint64_t *);
bool vafir_output_clock(uint64_t, uint64_t, uint64_t *);
bool vafir_output_status(uint64_t, uint64_t *);
bool vafir_previous(uint64_t, uint64_t);
bool vafir_primary_layout(uint64_t);
bool vafir_queued(uint64_t, uint64_t, uint64_t *);
bool vafir_ready(uint64_t);
bool vafir_release_channels(uint64_t);
bool vafir_release_fade(uint64_t, uint64_t, uint64_t);
bool vafir_release_impulse(uint64_t, uint64_t);
bool vafir_release_segment(uint64_t, uint64_t, uint64_t);
bool vafir_sample_formats(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vafir_segments(uint64_t, uint64_t, uint64_t *);
bool vafir_send(uint64_t, uint64_t, uint64_t *);
bool vafir_set_loading(uint64_t, uint64_t, uint64_t);
bool vafir_stop_input(uint64_t, uint64_t, uint64_t);
bool vafir_switch(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vafir_too_long(uint64_t, uint64_t, uint64_t);
bool vafir_wanted(uint64_t, uint64_t *);
#endif
