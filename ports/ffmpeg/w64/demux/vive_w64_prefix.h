/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_W64_PREFIX_H
#define VIVE_W64_PREFIX_H
#include <stdbool.h>
#include <stdint.h>
bool vive_w64_prefix_magic(uint64_t kind, uint64_t expected);
bool vive_w64_prefix_open(uint64_t ctx, uint64_t invalid, uint64_t no_memory, uint64_t *status);
bool ff_vive_w64_prefix_riff(uint64_t ctx, uint64_t *status);
bool ff_vive_w64_prefix_guid(uint64_t ctx, uint64_t *kind);
bool ff_vive_w64_prefix_size(uint64_t ctx, uint64_t *fits);
bool ff_vive_w64_prefix_wave(uint64_t ctx);
bool ff_vive_w64_prefix_missing(uint64_t ctx);
bool ff_vive_w64_prefix_mark(uint64_t ctx);
bool ff_vive_w64_prefix_stream(uint64_t ctx, uint64_t *created);
#endif
