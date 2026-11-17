/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VORBIS_ENC_PACKET_ABI_H
#define VORBIS_ENC_PACKET_ABI_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

bool vep_allocate_frame(uint64_t *);
bool vep_attach_skip(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vep_available(uint64_t, uint64_t *);
bool vep_buffer_error(uint64_t);
bool vep_channel_submap(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vep_clear_plane(uint64_t, uint64_t, uint64_t);
bool vep_clone_input(uint64_t, uint64_t *);
bool vep_code_floor(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vep_couple(uint64_t, uint64_t, uint64_t, uint64_t);
bool vep_coupling_channels(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vep_dequeue(uint64_t, uint64_t *, uint64_t *);
bool vep_enqueue(uint64_t, uint64_t);
bool vep_fit(uint64_t, uint64_t, uint64_t, uint64_t);
bool vep_flush(uint64_t);
bool vep_frame_buffer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vep_mode_mapping(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vep_move_audio(uint64_t, uint64_t, uint64_t, uint64_t);
bool vep_normalize(uint64_t, uint64_t);
bool vep_packet_buffer(uint64_t, uint64_t, uint64_t *);
bool vep_put_bits(uint64_t, uint64_t, uint64_t);
bool vep_queue_timing(uint64_t, uint64_t *);
bool vep_read_plane(uint64_t, uint64_t, uint8_t *, size_t);
bool vep_release_frame(uint64_t);
bool vep_residue(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vep_submap_floor(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vep_submap_residue(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vep_take_timing(uint64_t, uint64_t, uint64_t *);
bool vep_transform(uint64_t, uint64_t, uint64_t);
bool vep_window_mul(uint64_t, uint64_t, uint64_t, uint64_t);
bool vep_window_scale(uint64_t, uint64_t, uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vep_move(uint64_t job, uint8_t *samples, size_t samples_len, uint8_t *saved,
                   size_t saved_len, uint8_t *scratch, size_t scratch_len, uint64_t channels,
                   uint64_t half, uint64_t subframe, uint64_t have_saved);
bool vive_vep_packet(uint64_t job, uint64_t has_frame, uint64_t remaining, uint64_t log_size,
                     uint64_t subframe, uint64_t channels, uint64_t modes, uint64_t nomem,
                     uint64_t invalid, uint64_t *status, uint64_t *emitted);
#endif
#endif
