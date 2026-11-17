/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MLP_FORMAT_EXPORTS_H
#define VIVE_MLP_FORMAT_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_mlp_format_probe(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_mlp_format_header(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_mlp_format_audio(uint64_t, uint64_t *);
bool ff_vive_mlp_format_seekback(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mlp_format_read(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_mlp_format_clock(uint64_t, uint64_t);
bool ff_vive_mlp_format_rewind(uint64_t, uint64_t);
#endif
