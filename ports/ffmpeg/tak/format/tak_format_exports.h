/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TAK_FORMAT_EXPORTS_H
#define VIVE_TAK_FORMAT_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_tak_format_probe(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result);
bool vive_tak_format_header(uint64_t x0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_tak_format_packet(uint64_t x0, uint64_t x1, uint64_t *result);

bool ff_vive_takfmt_open(uint64_t, uint64_t *);
bool ff_vive_takfmt_bounds(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_takfmt_set_bounds(uint64_t, uint64_t, uint64_t);
bool ff_vive_takfmt_scalar(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_takfmt_seek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_takfmt_eof(uint64_t, uint64_t *);
bool ff_vive_takfmt_tell(uint64_t, uint64_t *);
bool ff_vive_takfmt_seekable(uint64_t, uint64_t *);
bool ff_vive_takfmt_ape(uint64_t);
bool ff_vive_takfmt_has_info(uint64_t, uint64_t *);
bool ff_vive_takfmt_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_takfmt_crc_start(uint64_t, uint64_t);
bool ff_vive_takfmt_read(uint64_t, uint64_t, uint64_t *);
bool ff_vive_takfmt_crc_value(uint64_t, uint64_t *);
bool ff_vive_takfmt_crc_error(uint64_t, uint64_t);
bool ff_vive_takfmt_streaminfo(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_takfmt_duration(uint64_t, uint64_t);
bool ff_vive_takfmt_mask(uint64_t, uint64_t);
bool ff_vive_takfmt_channels(uint64_t, uint64_t);
bool ff_vive_takfmt_attach(uint64_t, uint64_t);
bool ff_vive_takfmt_prefix(uint64_t, uint64_t *);
bool ff_vive_takfmt_version(uint64_t, uint64_t);
bool ff_vive_takfmt_release(uint64_t);
bool ff_vive_takfmt_read_md5(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_takfmt_md5(uint64_t, const uint8_t *, size_t);
bool ff_vive_takfmt_partial(uint64_t, uint64_t *);
bool ff_vive_takfmt_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_takfmt_packet_stream(uint64_t, uint64_t);
#endif
