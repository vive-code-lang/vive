/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_DECODER_H
#define VIVE_PRORES_DECODER_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include "planes.h"
#include "value-results/vive_prores_decode_profile.h"

bool vive_prores_decode_frame(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_prores_read_quant(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *,
                            size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_prores_permute(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t);
bool ff_vive_pr_bad(uint64_t, uint64_t);
bool ff_vive_pr_dimensions(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_pr_raw(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_pr_format(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_pr_color(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_pr_quant(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_pr_size(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_pr_geometry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_pr_table_reset(uint64_t);
bool ff_vive_pr_table_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_pr_table_adopt(uint64_t, uint64_t, uint64_t);
bool ff_vive_pr_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_pr_begin(uint64_t);
bool ff_vive_pr_frame_buffer(uint64_t);
bool ff_vive_pr_hw_drop(uint64_t);
bool ff_vive_pr_hw_alloc(uint64_t);
bool ff_vive_pr_finish_setup(uint64_t, uint64_t *);
bool ff_vive_pr_hw_start(uint64_t);
bool ff_vive_pr_hw_slice(uint64_t, uint64_t);
bool ff_vive_pr_hw_end(uint64_t);
bool ff_vive_pr_execute(uint64_t);
bool ff_vive_pr_failed(uint64_t, uint64_t, uint64_t *);
bool ff_vive_pr_damage(uint64_t, uint64_t);
bool ff_vive_pr_second(uint64_t);
bool ff_vive_pr_publish(uint64_t, uint64_t);
#endif
