/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_RAW_FRAME_API_H
#define VIVE_PRORES_RAW_FRAME_API_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_prores_raw_decode_frame(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t,
                                  const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
#endif
bool ff_vive_prr_profile(uint64_t, uint64_t);
bool ff_vive_prr_unsupported(uint64_t, uint64_t, uint64_t);
bool ff_vive_prr_version(uint64_t, uint64_t);
bool ff_vive_prr_resize(uint64_t, uint64_t, uint64_t);
bool ff_vive_prr_coded_size(uint64_t, uint64_t, uint64_t);
bool ff_vive_prr_choose_format(uint64_t);
bool ff_vive_prr_invalid_alignment(uint64_t, uint64_t);
bool ff_vive_prr_grid(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_prr_tile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_prr_buffer(uint64_t, uint64_t *);
bool ff_vive_prr_execute(uint64_t);
bool ff_vive_prr_hw_alloc(uint64_t);
bool ff_vive_prr_hw_start(uint64_t);
bool ff_vive_prr_hw_slice(uint64_t, uint64_t);
bool ff_vive_prr_hw_end(uint64_t);
bool ff_vive_prr_hw_drop(uint64_t);

#endif
