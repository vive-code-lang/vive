/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MXF_DEMUX_H
#define VIVE_MXF_DEMUX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mxf_read_ber(uint64_t x0, uint64_t x1, uint64_t *result0, uint64_t *result1);
bool vive_mxf_read_sync(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t *result);
bool vive_mxf_klv_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_mxf_probe_key(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_mxf_track(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_mxf_body_sid(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
#endif
bool ff_vive_mxf_feof(uint64_t, uint64_t *);
bool ff_vive_mxf_key_tail(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxf_klv_at(uint64_t, uint64_t);
bool ff_vive_mxf_klv_length(uint64_t, uint64_t);
bool ff_vive_mxf_klv_next(uint64_t, uint64_t);
bool ff_vive_mxf_partition(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mxf_r8(uint64_t, uint64_t *);
bool ff_vive_mxf_rb32(uint64_t, uint64_t *);
bool ff_vive_mxf_tell(uint64_t, uint64_t *);
bool ff_vive_mxf_track_info(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
