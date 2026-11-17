/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MLP_PARSER_H
#define VIVE_FFMPEG_MLP_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_mlp_overread(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_mlp_parser(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mlp_packet(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mlp_combine(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mlp_rolling(uint64_t, uint64_t);
bool ff_vive_mlp_restore(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mlp_combine_warning(uint64_t);
bool ff_vive_mlp_parity_warning(uint64_t);
bool ff_vive_mlp_parser_major(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                              uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mlp_parser_metadata(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
