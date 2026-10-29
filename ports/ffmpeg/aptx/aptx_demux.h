/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_APTX_DEMUX_H
#define VIVE_APTX_DEMUX_H

#include <stdbool.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_aptx_block_size(uint64_t, uint64_t *);
bool vive_aptx_read_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aptx_read_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
bool ff_vive_aptx_new_stream(uint64_t, uint64_t *);
bool ff_vive_aptx_describe(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_aptx_flags(uint64_t, uint64_t);
bool ff_vive_packet_read(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);

#endif
