/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_G728_EXPORTS_H
#define VIVE_G728_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_dsp_dot_bits(const uint8_t *, size_t, const uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_g728_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_g728_setup(uint64_t, uint64_t);
bool ff_vive_g728_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_g728_render(uint64_t, const uint8_t *, size_t);
bool vive_g728_init(uint8_t *, size_t, uint64_t);
bool vive_g728_tables(uint8_t *, size_t, uint64_t);
bool vive_g728_packet(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                      uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_g728_stream(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_g728_read(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_g728_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_g728_receive(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_g728_format_header(uint64_t, uint64_t *);
bool vive_g728_format_packet(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
#endif
