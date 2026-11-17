/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_HEADER_H
#define VIVE_MKV_HEADER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_header_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_header_doc_type(const uint8_t *, size_t, uint64_t *);
bool vive_mkv_header_matches(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_mkv_header_copy_bytes(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_mkv_header_attachments(uint64_t, uint64_t, uint64_t *);
bool vive_mkv_header_chapters(uint64_t, uint64_t);

bool ff_vive_mkv_h_associate(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_h_attachment(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_h_attachments(uint64_t, uint64_t *);
bool ff_vive_mkv_h_bad_attachment(uint64_t);
bool ff_vive_mkv_h_blob(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_h_chapter(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_h_chapters(uint64_t);
bool ff_vive_mkv_h_codec(uint64_t, uint64_t);
bool ff_vive_mkv_h_creation(uint64_t, uint64_t);
bool ff_vive_mkv_h_duration(uint64_t, uint64_t);
bool ff_vive_mkv_h_ebml(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_h_erase_duration(uint64_t);
bool ff_vive_mkv_h_id(uint64_t, uint64_t *);
bool ff_vive_mkv_h_indices(uint64_t);
bool ff_vive_mkv_h_log(uint64_t, uint64_t);
bool ff_vive_mkv_h_metadata(uint64_t, uint64_t *);
bool ff_vive_mkv_h_mime_name(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_h_new_chapter(uint64_t, uint64_t);
bool ff_vive_mkv_h_offset(uint64_t, uint64_t);
bool ff_vive_mkv_h_picture(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_h_recorded_date(uint64_t, uint64_t *);
bool ff_vive_mkv_h_release(uint64_t);
bool ff_vive_mkv_h_resync(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_h_scale(uint64_t, uint64_t);
bool ff_vive_mkv_h_seekhead(uint64_t);
bool ff_vive_mkv_h_segment(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_h_start(uint64_t, uint64_t);
bool ff_vive_mkv_h_stream_meta(uint64_t, uint64_t);
bool ff_vive_mkv_h_stream_new(uint64_t, uint64_t *);
bool ff_vive_mkv_h_tags(uint64_t);
bool ff_vive_mkv_h_tell(uint64_t, uint64_t *);
bool ff_vive_mkv_h_times(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_h_tracks(uint64_t, uint64_t *);
#endif
