/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VT_BITSTREAM_H
#define VIVE_VT_BITSTREAM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_h26x_escaped_size(const uint8_t *src, size_t bytes, uint64_t *size);
bool vive_vt_avcc_size(const uint8_t *sps, size_t sps_bytes, const uint8_t *pps, size_t pps_bytes,
                       uint64_t *size);
bool vive_vt_avcc_write(const uint8_t *sps, size_t sps_bytes, const uint8_t *pps, size_t pps_bytes,
                        uint8_t *record, size_t capacity, uint64_t signature, uint64_t *used);
bool vive_vt_parameter_unit(const uint8_t *raw, size_t bytes, uint8_t *record, size_t capacity,
                            uint64_t at, uint64_t *escaped_size);
bool vive_vt_hvcc_header(const uint8_t *compatibility, size_t count, uint8_t *record, size_t capacity,
                         uint64_t space, uint64_t tier, uint64_t profile, uint64_t progressive,
                         uint64_t interlaced, uint64_t nonpacked, uint64_t frame_only, uint64_t level,
                         uint64_t segmentation, uint64_t entropy, uint64_t tiles, uint64_t chroma,
                         uint64_t depth, uint64_t chroma_depth, uint64_t layers, uint64_t nested);
bool vive_vt_hvcc_group(uint8_t *record, size_t capacity, uint64_t at, uint64_t kind, uint64_t count);
bool vive_vt_hvcc_arrays(uint64_t job, uint64_t writing, uint64_t vps_slots, uint64_t sps_slots,
                         uint64_t pps_slots, uint64_t *size);
bool vive_vt_pixel_layout(uint64_t depth, uint64_t chroma_w, uint64_t chroma_h, uint64_t alpha,
                          uint64_t wide16, uint64_t high444, uint64_t low444, uint64_t high422,
                          uint64_t low422, uint64_t high420, uint64_t *family, uint64_t *precision);
bool vive_vt_esds_write(const uint8_t *config, size_t bytes, uint8_t *record, size_t capacity, uint64_t *used);
bool vive_vt_packet_write(const uint8_t *src, size_t bytes, uint8_t *dest, size_t capacity,
                          uint64_t prefixed, uint64_t *written);
bool vive_vt_avc_packet(uint64_t job, uint64_t is_avc, uint64_t first, uint64_t *status);
bool vive_vt_avc_parameters(const uint8_t *nal, size_t bytes, uint8_t *signature, size_t cached,
                            uint64_t job, uint64_t kind, uint64_t *changed);
#endif
bool vvt_parameter_unit(uint64_t job, uint64_t group, uint64_t index, uint64_t at, uint64_t writing,
                        uint64_t *present, uint64_t *bytes);
bool vvt_group_header(uint64_t job, uint64_t at, uint64_t kind, uint64_t count);
bool vvt_copy_sample(uint64_t job, uint64_t *status);
bool vvt_add_unit(uint64_t job, uint64_t *status);
bool vvt_initial_sps(uint64_t job, uint64_t *signature);
#endif
