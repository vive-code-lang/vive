/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_OGG_MUX_PAGES_H
#define VIVE_FFMPEG_OGG_MUX_PAGES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ogg_mux_page_seal(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_mux_page_append(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                              uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ogg_mux_page_buffer(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
#endif
bool ff_vive_op_stream(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                       uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_op_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_op_clone(uint64_t, uint64_t *);
bool ff_vive_op_reset(uint64_t, uint64_t);
bool ff_vive_op_first_link(uint64_t, uint64_t *);
bool ff_vive_op_load_link(uint64_t, uint64_t *);
bool ff_vive_op_next_link(uint64_t, uint64_t *);
bool ff_vive_op_link(uint64_t, uint64_t);
bool ff_vive_op_release(uint64_t, uint64_t *);
bool ff_vive_op_store_link(uint64_t, uint64_t);
bool ff_vive_op_node_clock(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_op_node_count(uint64_t, uint64_t, uint64_t *);
bool ff_vive_op_emit(uint64_t, uint64_t, uint64_t);
bool ff_vive_op_piece(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
