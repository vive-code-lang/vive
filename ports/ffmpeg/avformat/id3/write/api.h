/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ID3_WRITER_H
#define VIVE_ID3_WRITER_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
bool vive_id3_write_date(const uint8_t *p0, size_t n0, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_id3_write_entry(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, uint64_t *result);
bool vive_id3_write_finish(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_id3_write_metadata(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_id3_write_picture(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_id3_write_start(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool ff_vive_idw_buffer(uint64_t *, uint64_t *);
bool ff_vive_idw_convert(uint64_t, uint64_t);
bool ff_vive_idw_copy(uint64_t, uint64_t);
bool ff_vive_idw_dictionary(uint64_t, uint64_t);
bool ff_vive_idw_entry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_idw_escape(uint64_t, uint64_t);
bool ff_vive_idw_fill(uint64_t, uint64_t);
bool ff_vive_idw_high(uint64_t, uint64_t *);
bool ff_vive_idw_image(uint64_t, uint64_t);
bool ff_vive_idw_length(uint64_t, uint64_t);
bool ff_vive_idw_mime(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_idw_name(uint64_t, uint64_t, uint64_t *);
bool ff_vive_idw_next(uint64_t, uint64_t *);
bool ff_vive_idw_number(uint64_t, uint64_t, uint64_t);
bool ff_vive_idw_put(uint64_t, const uint8_t *, size_t);
bool ff_vive_idw_release(uint64_t);
bool ff_vive_idw_reset(uint64_t);
bool ff_vive_idw_seek(uint64_t, uint64_t);
bool ff_vive_idw_size(uint64_t, uint64_t *);
bool ff_vive_idw_split(uint64_t);
bool ff_vive_idw_standardize(uint64_t);
bool ff_vive_idw_string(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_idw_table(uint64_t, uint64_t, uint64_t *);
bool ff_vive_idw_tell(uint64_t, uint64_t *);
bool ff_vive_idw_time(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_idw_title(uint64_t, uint64_t *);
bool ff_vive_idw_type(uint64_t, uint64_t, uint64_t *);
bool ff_vive_idw_unknown(uint64_t);
bool ff_vive_idw_value(uint64_t, uint64_t, uint64_t *);
#endif
