/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_OGG_MUX_HEADERS_H
#define VIVE_FFMPEG_OGG_MUX_HEADERS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ogg_mux_header_ident(uint64_t, const uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ogg_mux_header_prefix(uint64_t, uint8_t *, size_t);
bool vive_ogg_mux_header_build(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_mux_header_comment(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
bool ff_vive_oh_convert(uint64_t);
bool ff_vive_oh_measure(uint64_t, uint64_t *);
bool ff_vive_oh_open_comments(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_oh_write_comments(uint64_t);
bool ff_vive_oh_framing(uint64_t);
bool ff_vive_oh_reserve(uint64_t, uint64_t, uint64_t *);
bool ff_vive_oh_length(uint64_t, uint64_t);
bool ff_vive_oh_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_oh_set_time_base(uint64_t);
bool ff_vive_oh_ident(uint64_t, uint64_t);
bool ff_vive_oh_metadata(uint64_t, uint64_t, uint64_t *);
bool ff_vive_oh_prefix(uint64_t, uint64_t);
bool ff_vive_oh_mark_vp8(uint64_t);
#endif
