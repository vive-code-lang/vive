/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MOV_SAMPLE_SIZES_H
#define VIVE_MOV_SAMPLE_SIZES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_mov_unpack_sizes(const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mov_stts_run(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mov_ctts_run(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *, uint64_t *, uint64_t *);
bool vive_mov_sync_sample(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mov_packet_flags(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_mov_mp3_parser(const uint8_t *, size_t, uint64_t *);
bool vive_mov_handbrake_version(const uint8_t *,size_t,uint64_t *);
bool vive_mov_audio_group(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool vive_mov_alac_config(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *);
bool vive_mov_flac_header(const uint8_t *,size_t,uint64_t *);
bool vive_mov_cover_type(const uint8_t *,size_t,uint64_t,uint64_t *);
#endif
