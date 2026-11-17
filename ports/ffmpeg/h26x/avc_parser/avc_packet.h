/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_PARSER_PACKET_H
#define VIVE_FFMPEG_AVC_PARSER_PACKET_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_packet_init(uint64_t);
bool vive_avc_packet_close(uint64_t);
bool vive_avc_packet_nals(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_packet_parse(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif

bool vv_avcp_seed(uint64_t, uint64_t, uint64_t);
bool vv_avcp_drop_buffer(uint64_t);
bool vv_avcp_drop_sei(uint64_t);
bool vv_avcp_drop_parameters(uint64_t);
bool vv_avcp_defaults(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_avcp_reserve(uint64_t, uint64_t);
bool vv_avcp_release(uint64_t);
bool vv_avcp_extract(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vv_avcp_header(uint64_t, uint64_t *);
bool vv_avcp_tag(uint64_t, uint64_t, uint64_t);
bool vv_avcp_sps(uint64_t);
bool vv_avcp_pps(uint64_t);
bool vv_avcp_sei(uint64_t);
bool vv_avcp_slice(uint64_t);
bool vv_avcp_bad_size(uint64_t, uint64_t, uint64_t);
bool vv_avcp_missing(uint64_t, uint64_t);
bool vv_avcp_first(uint64_t);
bool vv_avcp_extra(uint64_t);
bool vv_avcp_boundary(uint64_t, uint64_t *);
bool vv_avcp_combine(uint64_t, uint64_t);
bool vv_avcp_replay(uint64_t, uint64_t);
bool vv_avcp_no_output(uint64_t, uint64_t *);
bool vv_avcp_visit(uint64_t);
bool vv_avcp_timing(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vv_avcp_publish_timing(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_avcp_stamps(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vv_avcp_publish_stamps(uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_avcp_output(uint64_t);

#endif
