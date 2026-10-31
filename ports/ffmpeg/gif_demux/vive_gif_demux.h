/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_GIF_DEMUX_H
#define VIVE_GIF_DEMUX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_gif_demux_probe(const uint8_t *, size_t);
bool vive_gif_demux_application_id(const uint8_t *, size_t);
bool vive_gif_demux_block_window(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_gif_demux_header(uint64_t, uint64_t, uint64_t);
bool vive_gif_demux_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_gifd_read(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_gifd_app_id(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_gifd_block_window(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_gifd_next(uint64_t, uint64_t *);
bool ff_vive_gifd_seekback(uint64_t, uint64_t);
bool ff_vive_gifd_tell(uint64_t, uint64_t *);
bool ff_vive_gifd_seek(uint64_t, uint64_t);
bool ff_vive_gifd_skip(uint64_t, uint64_t, uint64_t *);
bool ff_vive_gifd_stream(uint64_t);
bool ff_vive_gifd_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_gifd_loop(uint64_t, uint64_t, uint64_t);
bool ff_vive_gifd_comment_start(uint64_t);
bool ff_vive_gifd_comment_read(uint64_t, uint64_t);
bool ff_vive_gifd_comment_end(uint64_t, uint64_t);
bool ff_vive_gifd_rewind(uint64_t);
bool ff_vive_gifd_advance(uint64_t, uint64_t);
bool ff_vive_gifd_allocate(uint64_t, uint64_t);
bool ff_vive_gifd_fill(uint64_t, uint64_t *);
bool ff_vive_gifd_shrink(uint64_t, uint64_t);
bool ff_vive_gifd_release(uint64_t);
#endif
