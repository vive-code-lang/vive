/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_RECORDS_API_H
#define VIVE_FFPROBE_RECORDS_API_H
#include "output_api.h"

bool vive_ffprobe_record_frame(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t x18, uint64_t x19);
bool vive_ffprobe_record_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16);
bool vive_ffprobe_record_prefix(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t *result);
bool vive_ffprobe_record_subtitle(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7);

bool ff_vive_record_alpha_name(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_record_aspect(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_record_audio(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_record_chroma_name(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_record_close_section(uint64_t);
bool ff_vive_record_colors(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_record_flush(uint64_t);
bool ff_vive_record_frame_log(uint64_t, uint64_t);
bool ff_vive_record_frame_section(uint64_t);
bool ff_vive_record_frame_sides(uint64_t, uint64_t, uint64_t);
bool ff_vive_record_frame_tags(uint64_t, uint64_t);
bool ff_vive_record_layout_text(uint64_t, uint64_t);
bool ff_vive_record_media_name(uint64_t, uint64_t *);
bool ff_vive_record_packet_data(uint64_t, uint64_t);
bool ff_vive_record_packet_flag_text(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_record_packet_hash(uint64_t, uint64_t);
bool ff_vive_record_packet_metadata(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_record_packet_section(uint64_t);
bool ff_vive_record_packet_side(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_record_packet_tags(uint64_t, uint64_t);
bool ff_vive_record_picture_char(uint64_t, uint64_t *);
bool ff_vive_record_pixel_name(uint64_t, uint64_t *);
bool ff_vive_record_pixel_prefix(uint64_t, uint64_t, uint64_t);
bool ff_vive_record_primaries_name(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_record_range_name(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_record_release_dict(uint64_t);
bool ff_vive_record_sample_name(uint64_t, uint64_t *);
bool ff_vive_record_sides_section(uint64_t);
bool ff_vive_record_space_name(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_record_subtitle_section(uint64_t);
bool ff_vive_record_swapped_pixel(uint64_t, uint64_t *);
bool ff_vive_record_transfer_name(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_record_unpack(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_record_video(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
