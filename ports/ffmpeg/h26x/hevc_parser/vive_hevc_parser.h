/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEVC_PARSER_H
#define VIVE_FFMPEG_HEVC_PARSER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_parse_packet(const uint8_t *src, size_t size, uint64_t job,
                            uint64_t *consumed);
bool vive_hevc_slice_syntax(const uint8_t *src, size_t size, uint64_t job,
                            uint64_t kind, uint64_t temporal, uint64_t timing,
                            uint64_t limit, uint64_t invalid, uint64_t start, uint64_t *pos,
                            uint64_t *outcome);
bool vive_hevc_picture_order(uint64_t bits, uint64_t previous, uint64_t low,
                             uint64_t kind, uint64_t *poc);
#endif

bool ff_vive_hevc_parser_state(uint64_t job, uint64_t *has_extra, uint64_t *parsed,
                               uint64_t *complete, uint64_t *window, uint64_t *active);
bool ff_vive_hevc_parser_extra(uint64_t job);
bool ff_vive_hevc_parser_scan(uint64_t job, uint64_t window, uint64_t active);
bool ff_vive_hevc_parser_combine(uint64_t job, uint64_t next, uint64_t *failed, uint64_t *current,
                                 uint64_t *original);
bool ff_vive_hevc_parser_publish(uint64_t job, uint64_t present);
bool ff_vive_hevc_parser_defaults(uint64_t job, uint64_t pict, uint64_t key, uint64_t structure);
bool ff_vive_hevc_parser_reset_sei(uint64_t job);
bool ff_vive_hevc_parser_split(uint64_t job, uint64_t *error, uint64_t *count);
bool ff_vive_hevc_parser_nal(uint64_t job, uint64_t index, uint64_t *kind, uint64_t *layer,
                             uint64_t *temporal, uint64_t *timing);
bool ff_vive_hevc_parser_vps(uint64_t job);
bool ff_vive_hevc_parser_sps(uint64_t job);
bool ff_vive_hevc_parser_pps(uint64_t job);
bool ff_vive_hevc_parser_sei(uint64_t job);
bool ff_vive_hevc_parser_repeat(uint64_t job, uint64_t count);
bool ff_vive_hevc_parser_structure(uint64_t job, uint64_t value);
bool ff_vive_hevc_parser_key(uint64_t job);
bool ff_vive_hevc_parser_slice(uint64_t job, uint64_t kind, uint64_t temporal,
                               uint64_t timing, uint64_t *outcome);
bool ff_vive_hevc_parser_lookup(uint64_t job, uint64_t id, uint64_t *exists);
bool ff_vive_hevc_parser_geometry(uint64_t job, uint64_t *width, uint64_t *height, uint64_t *left,
                                  uint64_t *right, uint64_t *top, uint64_t *bottom);
bool ff_vive_hevc_parser_set_geometry(uint64_t job, uint64_t width, uint64_t height);
bool ff_vive_hevc_parser_timing(uint64_t job, uint64_t *has_vps, uint64_t *vnum, uint64_t *vden,
                                uint64_t *has_sps, uint64_t *snum, uint64_t *sden);
bool ff_vive_hevc_parser_rate(uint64_t job, uint64_t num, uint64_t den);
bool ff_vive_hevc_parser_placement(uint64_t job, uint64_t *dependent, uint64_t *ctb_width,
                                   uint64_t *ctb_height);
bool ff_vive_hevc_parser_flags(uint64_t job, uint64_t *extra, uint64_t *output, uint64_t *plane,
                               uint64_t *bits, uint64_t *previous);
bool ff_vive_hevc_parser_type(uint64_t job, uint64_t value);
bool ff_vive_hevc_parser_poc(uint64_t job, uint64_t poc, uint64_t update_previous);
bool ff_vive_hevc_parser_bad_pps(uint64_t job, uint64_t value);
bool ff_vive_hevc_parser_bad_address(uint64_t job, uint64_t value);
bool ff_vive_hevc_parser_bad_type(uint64_t job, uint64_t value);
bool ff_vive_hevc_parser_missing(uint64_t job);

#endif
