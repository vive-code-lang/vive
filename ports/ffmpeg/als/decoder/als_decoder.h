/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ALS_DECODER_H
#define VIVE_FFMPEG_ALS_DECODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "als_block_exports.h"
bool vive_als_close(uint64_t, uint64_t, uint64_t);
bool vive_als_config(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_als_crc_order(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_als_decode_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_als_frame_header(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_als_history(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_als_map(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_als_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_als_output(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_als_reset(uint8_t *, size_t, uint64_t);
bool vive_als_schedule(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_als_channel_map(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_als_init_bits(uint64_t, uint64_t *);
bool ff_vive_als_read_frame(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_als_partitions(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_als_block_length(uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_independent(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_paired(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_channel_ready(uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_reset_dependencies(uint64_t);
bool ff_vive_als_read_channel_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_read_weights(uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_undo_channel(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_decode_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_save_history(uint64_t, uint64_t);
bool ff_vive_als_highest(uint64_t, uint64_t);
bool ff_vive_als_read_floats(uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_remaining(uint64_t, uint64_t *);
bool ff_vive_als_bit_count(uint64_t, uint64_t *);
bool ff_vive_als_acquire_frame(uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_write_output(uint64_t, uint64_t *);
bool ff_vive_als_update_crc(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool ff_vive_als_check_output_crc(uint64_t, uint64_t *);
bool ff_vive_als_frame_note(uint64_t, uint64_t, uint64_t);
bool ff_vive_als_reserve(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_release(uint64_t, uint64_t);
bool ff_vive_als_bind_row(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_als_reserve_plane(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_release_plane(uint64_t, uint64_t);
bool ff_vive_als_mlz_open(uint64_t, uint64_t *);
bool ff_vive_als_mlz_close(uint64_t);
bool ff_vive_als_bgmc_open(uint64_t, uint64_t *);
bool ff_vive_als_bgmc_close(uint64_t);
bool ff_vive_als_read_config(uint64_t, uint64_t *);
bool ff_vive_als_parameters(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_als_set_format(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_als_set_precision(uint64_t, uint64_t, uint64_t);
bool ff_vive_als_open_note(uint64_t, uint64_t, uint64_t);
#endif
