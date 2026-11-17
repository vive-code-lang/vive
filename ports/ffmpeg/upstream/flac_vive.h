/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_FLAC_H
#define VIVE_FFMPEG_FLAC_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_flac_frame(const uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t channels, uint64_t rate, uint64_t bits,
                     uint64_t max_block, uint64_t *pcm_bytes, uint64_t *consumed_bytes);

bool vive_flac_packet_kind(const uint8_t *, size_t, uint64_t had_info, uint64_t *kind);
bool vive_flac_metadata_bytes(const uint8_t *, size_t, uint64_t *consumed);
bool vive_flac_decode_streaminfo(const uint8_t *, size_t, uint64_t inline_header,
                                 uint64_t *max_block, uint64_t *max_frame, uint64_t *rate,
                                 uint64_t *channels, uint64_t *bps, uint64_t *samples,
                                 uint64_t *status);
bool vive_flac_decode_header(const uint8_t *, size_t, uint64_t *first, uint64_t *block,
                             uint64_t *assignment, uint64_t *channels, uint64_t *rate,
                             uint64_t *bps, uint64_t *number, uint64_t *variable);
bool vive_flac_frame_context(uint64_t old_bps, uint64_t old_rate, uint64_t old_max_block,
                             uint64_t header_bps, uint64_t header_rate, uint64_t block,
                             uint64_t *bps, uint64_t *rate, uint64_t *max_block, uint64_t *status);
bool vive_flac_decode_body(const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t channels, uint64_t bps, uint64_t block, uint64_t assignment,
                           uint64_t first, uint64_t crc_mode, uint64_t buggy, uint64_t packing,
                           uint64_t *pcm_bytes, uint64_t *consumed, uint64_t *crc_action, uint64_t *overread,
                           uint64_t *issue, uint64_t *first_arg, uint64_t *second_arg);
bool vive_flac_decode_width(uint64_t bps, uint64_t requested, uint64_t *width);
bool vive_flac_output_plane(const uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t channels, uint64_t plane, uint64_t planar,
                            uint64_t input_width, uint64_t width, uint64_t big_endian);

bool vive_flac_decoder_open(uint64_t job, const uint8_t *src, size_t size, uint8_t *state,
                            size_t state_size, uint64_t inline_header, uint64_t requested,
                            uint64_t invalid, uint64_t *status);
bool vive_flac_decoder_receive(uint64_t job, const uint8_t *src, size_t size, uint8_t *state,
                               size_t state_size, uint64_t requested, uint64_t crc_mode,
                               uint64_t buggy, uint64_t invalid, uint64_t external,
                               uint64_t *result, uint64_t *published);

bool ff_vive_flac_current_layout(uint64_t job, uint64_t *count, uint64_t *specified);
bool ff_vive_flac_install_layout(uint64_t job, uint64_t mask);
bool ff_vive_flac_set_rate(uint64_t job, uint64_t rate);
bool ff_vive_flac_set_depth(uint64_t job, uint64_t depth);
bool ff_vive_flac_set_format(uint64_t job, uint64_t width);
bool ff_vive_flac_reserve(uint64_t job, uint64_t channels, uint64_t bound, uint64_t *status);
bool ff_vive_flac_diagnose(uint64_t job, uint64_t event, uint64_t first, uint64_t second);
bool ff_vive_flac_reconstruct(uint64_t job, const uint8_t *src, size_t size, uint64_t expected,
                              uint64_t channels, uint64_t bps, uint64_t block, uint64_t assignment,
                              uint64_t first, uint64_t crc_mode, uint64_t buggy,
                              uint64_t *used, uint64_t *consumed, uint64_t *crc_action, uint64_t *overread,
                           uint64_t *issue, uint64_t *first_arg, uint64_t *second_arg);
bool ff_vive_flac_request_frame(uint64_t job, uint64_t samples, uint64_t *status,
                                uint64_t *width, uint64_t *planar);
bool ff_vive_flac_deliver_plane(uint64_t job, uint64_t pcm_used, uint64_t channels,
                                uint64_t plane, uint64_t planar, uint64_t input_width, uint64_t width);

#endif
