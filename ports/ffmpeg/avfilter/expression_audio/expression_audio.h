/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_EXPRESSION_AUDIO_H
#define VIVE_EXPRESSION_AUDIO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_expression_cleanup(uint64_t, uint64_t);
bool vive_expression_filter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_expression_formats(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_expression_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_expression_input(uint64_t, uint64_t, uint64_t *);
bool vive_expression_list(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_expression_samples(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_expression_source(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_expression_state(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_expression_value(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool vae_advance(uint64_t, uint64_t);
bool vae_all_inputs(uint64_t, uint64_t *);
bool vae_allocate(uint64_t, uint64_t, uint64_t *);
bool vae_capture(uint64_t, uint64_t, uint64_t);
bool vae_configure_input(uint64_t, uint64_t *);
bool vae_copy_layout(uint64_t, uint64_t *);
bool vae_copy_props(uint64_t, uint64_t);
bool vae_declared_layout(uint64_t, uint64_t *);
bool vae_default_layout(uint64_t, uint64_t *);
bool vae_eof(uint64_t, uint64_t);
bool vae_evaluate(uint64_t, uint64_t, uint64_t, uint64_t);
bool vae_expressions(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vae_fill(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vae_free_array(uint64_t);
bool vae_free_expression(uint64_t, uint64_t);
bool vae_free_state(uint64_t);
bool vae_grow(uint64_t, uint64_t *);
bool vae_input_count(uint64_t, uint64_t *);
bool vae_message(uint64_t, uint64_t, uint64_t, uint64_t);
bool vae_output_layout(uint64_t, uint64_t *);
bool vae_parse_layout(uint64_t, uint64_t *, uint64_t *);
bool vae_parse_one(uint64_t, uint64_t, uint64_t *);
bool vae_parse_rate(uint64_t, uint64_t *);
bool vae_release(uint64_t);
bool vae_reset_index(uint64_t);
bool vae_sample_format(uint64_t, uint64_t *);
bool vae_sample_rate(uint64_t, uint64_t *);
bool vae_send(uint64_t, uint64_t, uint64_t *);
bool vae_stamp(uint64_t, uint64_t, uint64_t, uint64_t);
bool vae_use_input_layout(uint64_t);
#endif
