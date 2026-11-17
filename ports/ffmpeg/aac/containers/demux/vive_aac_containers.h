/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_CONTAINERS_H
#define VIVE_AAC_CONTAINERS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_aacd_probe(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_loas_probe(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_aacd_frame(const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_aacd_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aacd_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_loasd_header(uint64_t, uint64_t, uint64_t *);

bool ff_aacd_position(uint64_t, uint64_t *);
bool ff_aacd_octet(uint64_t, uint64_t *);
bool ff_aacd_poll_eof(uint64_t, uint64_t *);
bool ff_aacd_sticky_eof(uint64_t, uint64_t *);
bool ff_aacd_rewind_sync(uint64_t);
bool ff_aacd_get_header(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_aacd_append(uint64_t, uint64_t, uint64_t *);
bool ff_aacd_tag_header(uint64_t, uint64_t *, uint64_t *);
bool ff_aacd_read_dict(uint64_t);
bool ff_aacd_private_tags(uint64_t, uint64_t *, uint64_t *);
bool ff_aacd_copy_tags(uint64_t, uint64_t *);
bool ff_aacd_metadata_changed(uint64_t);
bool ff_aacd_clear_tags(uint64_t);
bool ff_aacd_release_packet(uint64_t);
bool ff_aacd_open_stream(uint64_t);
bool ff_aacd_id3v1(uint64_t);
bool ff_aacd_seekable_empty(uint64_t, uint64_t *);
bool ff_aacd_ape(uint64_t);
bool ff_aacd_restore(uint64_t, uint64_t);
bool ff_aacd_clock(uint64_t, uint64_t, uint64_t);
bool ff_loasd_open_stream(uint64_t);
bool ff_loasd_clock(uint64_t, uint64_t, uint64_t);
#endif
