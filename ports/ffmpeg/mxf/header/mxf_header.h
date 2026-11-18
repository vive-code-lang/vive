/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MXF_HEADER_H
#define VIVE_MXF_HEADER_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mxf_header_item(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, const uint8_t *p6, size_t n6, uint64_t *result);
bool vive_mxf_header_open(uint64_t x0, uint64_t x1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t *result);
#endif
bool ff_vive_mxf_header_attach(uint64_t);
bool ff_vive_mxf_header_backward(uint64_t, uint64_t *);
bool ff_vive_mxf_header_clear_current(uint64_t);
bool ff_vive_mxf_header_clear_uid(uint64_t);
bool ff_vive_mxf_header_current(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mxf_header_eof(uint64_t, uint64_t *);
bool ff_vive_mxf_header_extent(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mxf_header_footer(uint64_t, uint64_t *);
bool ff_vive_mxf_header_forward_end(uint64_t, uint64_t *);
bool ff_vive_mxf_header_index_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mxf_header_indexes(uint64_t, uint64_t *);
bool ff_vive_mxf_header_invalid(uint64_t, uint64_t *);
bool ff_vive_mxf_header_local_item(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxf_header_mark_end(uint64_t, uint64_t);
bool ff_vive_mxf_header_meta_alloc(uint64_t, uint64_t *);
bool ff_vive_mxf_header_meta_descriptor(uint64_t);
bool ff_vive_mxf_header_meta_free(uint64_t);
bool ff_vive_mxf_header_meta_save(uint64_t, uint64_t *);
bool ff_vive_mxf_header_meta_score(uint64_t);
bool ff_vive_mxf_header_meta_uid(uint64_t);
bool ff_vive_mxf_header_note(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mxf_header_packet(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mxf_header_part(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mxf_header_part_pos(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxf_header_parts(uint64_t, uint64_t *);
bool ff_vive_mxf_header_primer_uid(uint64_t, uint64_t);
bool ff_vive_mxf_header_raw_item(uint64_t, uint64_t *);
bool ff_vive_mxf_header_read16(uint64_t, uint64_t *);
bool ff_vive_mxf_header_read32(uint64_t, uint64_t *);
bool ff_vive_mxf_header_read64(uint64_t, uint64_t *);
bool ff_vive_mxf_header_read_entry(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxf_header_read_partition(uint64_t, uint64_t *);
bool ff_vive_mxf_header_repair(uint64_t, uint64_t);
bool ff_vive_mxf_header_run_in(uint64_t, uint64_t *);
bool ff_vive_mxf_header_save_packet(uint64_t);
bool ff_vive_mxf_header_seek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxf_header_seekable(uint64_t, uint64_t *);
bool ff_vive_mxf_header_set_backward(uint64_t);
bool ff_vive_mxf_header_set_footer(uint64_t, uint64_t);
bool ff_vive_mxf_header_set_run_in(uint64_t, uint64_t);
bool ff_vive_mxf_header_size(uint64_t, uint64_t *);
bool ff_vive_mxf_header_skip(uint64_t, uint64_t);
bool ff_vive_mxf_header_streams(uint64_t, uint64_t *);
bool ff_vive_mxf_header_structure(uint64_t, uint64_t *);
bool ff_vive_mxf_header_sync(uint64_t, uint64_t *);
bool ff_vive_mxf_header_tell(uint64_t, uint64_t *);
bool ff_vive_mxf_header_track(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mxf_header_units(uint64_t, uint64_t);
#endif
