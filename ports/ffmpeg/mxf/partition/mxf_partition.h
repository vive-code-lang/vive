/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MXF_PARTITION_H
#define VIVE_MXF_PARTITION_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mxf_primer(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_mxf_partition_pack(uint64_t x0, uint64_t x1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t *result);
bool vive_mxf_partition_score(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_mxf_metadata_add(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
#endif
bool ff_vive_mxf_add_partition(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxf_append_set(uint64_t, uint64_t *);
bool ff_vive_mxf_footer_partition(uint64_t, uint64_t);
bool ff_vive_mxf_part_rb32(uint64_t, uint64_t *);
bool ff_vive_mxf_part_rb64(uint64_t, uint64_t *);
bool ff_vive_mxf_part_skip(uint64_t, uint64_t);
bool ff_vive_mxf_part_tell(uint64_t, uint64_t *);
bool ff_vive_mxf_partition_issue(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mxf_partition_metadata(uint64_t);
bool ff_vive_mxf_partition_trace(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mxf_partition_uid(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mxf_pattern(uint64_t, uint64_t);
bool ff_vive_mxf_primer_bytes(uint64_t, uint64_t, uint64_t);
bool ff_vive_mxf_primer_new(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxf_prior_partition(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxf_set_discard(uint64_t);
bool ff_vive_mxf_set_match(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mxf_set_partition(uint64_t, uint64_t, uint64_t);
#endif
