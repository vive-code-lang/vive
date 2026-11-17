/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_FRAME_OUTPUT_H
#define VIVE_HEVC_FRAME_OUTPUT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_hhash_desc(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hhash_swap(uint64_t, uint64_t *);
bool ff_vive_hhash_has(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hhash_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hhash_report(uint64_t, uint64_t);
bool ff_vive_hout_grain(uint64_t, uint64_t *);
bool ff_vive_hout_aom(uint64_t);
bool ff_vive_hout_h274(uint64_t);
bool ff_vive_hout_hw(uint64_t, uint64_t *);
bool ff_vive_hout_hw_error(uint64_t);
bool ff_vive_hout_verify(uint64_t, uint64_t *);
bool ff_vive_hout_decoded(uint64_t);
bool ff_vive_hout_hdr_counts(uint64_t, uint64_t, uint64_t);
bool ff_vive_hout_common_sei(uint64_t, uint64_t *);
bool ff_vive_hout_timecode_data(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hout_timecode_count(uint64_t, uint64_t);
bool ff_vive_hout_timecode_item(uint64_t, uint64_t);
bool ff_vive_hout_consume_timecodes(uint64_t);
bool ff_vive_hout_hdr10_plus(uint64_t, uint64_t *);
bool ff_vive_hout_rpu(uint64_t, uint64_t *);
bool ff_vive_hout_dovi(uint64_t, uint64_t *);
bool ff_vive_hout_vivid(uint64_t, uint64_t *);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_hash_plane(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint8_t *, size_t, uint8_t *, size_t, uint64_t first, uint64_t stride,
                          uint64_t width, uint64_t height, uint64_t wide, uint64_t big, uint64_t *matched);
bool vive_hevc_hash_message(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t start, uint64_t plane, uint64_t matched, uint64_t *stop);
bool vive_hevc_verify_picture(uint64_t job, uint64_t width, uint64_t height, uint64_t big,
                              uint64_t invalid, uint64_t invalid_format, uint64_t *status);
bool vive_hevc_finish_picture(uint64_t job, uint64_t grain, uint64_t hardware, uint64_t check,
                              uint64_t md5, uint64_t explode, uint64_t bug, uint64_t *status);
bool vive_hevc_output_metadata(uint64_t job, uint64_t irap, uint64_t no_rasl, uint64_t mastering,
                               uint64_t light, uint64_t timecode, uint64_t timestamps,
                               uint64_t dynamic, uint64_t rpu, uint64_t vivid, uint64_t *status);
#endif
#endif
