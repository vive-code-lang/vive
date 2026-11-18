/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MPAUDIO_EXPORTS_H
#define VIVE_MPAUDIO_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_mpa_protected_crc(const uint8_t *, size_t, uint64_t bits, uint64_t expected, uint64_t *residue);
bool vive_mpa_alloc_select_kbps(uint64_t bitrate, uint64_t channels, uint64_t rate, uint64_t lsf, uint64_t *table);
bool vive_mpa_valid_header(uint64_t header);
bool vive_mpa_trace_header(uint64_t writer, uint8_t *fields, size_t size);
bool vive_mpa_header_fields(uint64_t header, uint8_t *, size_t, uint64_t *frame_bytes);
bool vive_mpa_header(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *frame_bytes);
bool vive_mpa_packet_regular(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_mp3_side_fields(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *main_offset, uint64_t *backstep, uint64_t *reason, uint64_t *cursor, uint64_t *rows);
bool vive_mp3_side_info(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *main_offset, uint64_t *backstep);
bool vive_mp3_scalefactor_bits(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *bits);
bool vive_mp3_scalefactors(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t *next, uint64_t *preflag);
bool vive_mp3_scalefactors_padded(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                                   uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                   uint64_t *next, uint64_t *preflag);
bool vive_mp3_huff_padded(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *next, uint64_t *values);
bool vive_mp3_huff_try(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *complete, uint64_t *next, uint64_t *values);
bool vive_mp3_exponents(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *written);
bool vive_mp3_requant_fixed(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, uint64_t, uint64_t, uint64_t *samples);
typedef bool ViveMp3Stereo(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *lines);
extern ViveMp3Stereo vive_mp3_stereo_fixed, vive_mp3_stereo_float;
bool vive_mp3_imdct_fixed(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                         uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *bands);
bool vive_mp3_synth_fixed(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *next_offset, uint64_t *next_dither);
bool vive_mp3_reorder(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *bands);
bool vive_mp3_antialias_fixed(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *boundaries);

typedef bool ViveMpaStereoFloat(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                                const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern ViveMpaStereoFloat vive_mp3_stereo_registered, vive_mp3_stereo_host;
#endif
