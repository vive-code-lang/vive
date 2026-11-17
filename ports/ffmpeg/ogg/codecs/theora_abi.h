/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_THEORA_H
#define VIVE_OGG_THEORA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_theora_allocate(uint64_t context, uint64_t *state);
bool ff_vive_theora_comment(uint64_t context, const uint8_t *packet, size_t size);
bool ff_vive_theora_warning(uint64_t context, uint64_t kind, uint64_t value);
bool ff_vive_theora_version(uint64_t context, uint64_t version);
bool ff_vive_theora_configure(uint64_t context, uint64_t width, uint64_t height, uint64_t rate,
                              uint64_t scale, uint64_t a, uint64_t b, uint64_t shift, uint64_t mask);
bool ff_vive_theora_resize(uint64_t context, uint64_t allocation, uint64_t *code);
bool ff_vive_theora_size(uint64_t context, uint64_t size);
bool ff_vive_theora_pad(uint64_t context, uint64_t at, uint64_t size);
bool ff_vive_theora_append(uint64_t context, uint64_t old, uint64_t total, const uint8_t *data,
                           size_t size, uint64_t *written);

bool vive_ogg_theora_read(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_theora_position(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t *, uint64_t *);
bool vive_ogg_theora_timing(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                            uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_theora_extra(uint8_t *, size_t, uint64_t, const uint8_t *, size_t, uint64_t *);
#endif
