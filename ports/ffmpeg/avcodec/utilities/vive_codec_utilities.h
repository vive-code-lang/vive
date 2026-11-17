/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CODEC_UTILITIES_H
#define VIVE_FFMPEG_CODEC_UTILITIES_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_cu_zero(uint8_t *, size_t, uint64_t *);
bool vive_cu_padded(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cu_native_load(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cu_native_store(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cu_xiph(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_cu_pair(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cu_classification(uint64_t, uint64_t, uint64_t *);
bool vive_cu_capability(uint64_t, uint64_t, uint64_t *);
bool vive_cu_name(uint64_t, uint64_t, uint64_t *);
bool vive_cu_profile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cu_hw_config(uint64_t, uint64_t, uint64_t *);
bool vive_cu_cpb(uint64_t, uint64_t *);
bool vive_cu_matrix(uint64_t, uint64_t, uint64_t *);
bool vive_cu_clock_bits(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cu_time_sei(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

/* Host projections used by the checked workers. */
bool ff_vive_cu_alloc_output(uint64_t, uint64_t *);
bool ff_vive_cu_codec_name(uint64_t, uint64_t *);
bool ff_vive_cu_cpb_delay(uint64_t, uint64_t);
bool ff_vive_cu_cpb_new(uint64_t *, uint64_t *);
bool ff_vive_cu_decoder(uint64_t, uint64_t *);
bool ff_vive_cu_descriptor(uint64_t, uint64_t *);
bool ff_vive_cu_descriptor_name(uint64_t, uint64_t *);
bool ff_vive_cu_encode_time(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cu_encoder(uint64_t, uint64_t *);
bool ff_vive_cu_error(uint64_t, uint64_t *);
bool ff_vive_cu_fast_malloc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cu_free_slot(uint64_t);
bool ff_vive_cu_hw_at(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cu_hw_table(uint64_t, uint64_t *);
bool ff_vive_cu_is_decoder(uint64_t, uint64_t *);
bool ff_vive_cu_limits(uint64_t *, uint64_t *);
bool ff_vive_cu_literal(uint64_t, uint64_t *);
bool ff_vive_cu_matrix(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cu_matrix_new(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cu_matrix_write(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cu_max(uint64_t *);
bool ff_vive_cu_profile_at(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cu_profiles(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cu_save_data(uint64_t, uint64_t);
bool ff_vive_cu_store_size(uint64_t, uint64_t);
bool ff_vive_cu_time_fields(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cu_time_head(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cu_time_input(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cu_warn_id(uint64_t);
bool ff_vive_cu_zero_memory(uint64_t, uint64_t);
bool ff_vive_cu_zero_size(uint64_t);
#endif
