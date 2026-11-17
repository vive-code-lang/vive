/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_LAYOUT_H
#define VIVE_AAC_LAYOUT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_aac_layout_count(const uint8_t *, size_t, uint64_t *);
bool vive_aac_layout_order(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_layout_default(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aac_layout_find(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_layout_frame(uint64_t, uint64_t, uint64_t *);
bool vive_aac_layout_output(uint64_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_layout_trial(uint64_t, uint64_t, uint64_t *);
bool vive_aac_layout_ga(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_layout_eld(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_layout_asc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_layout_asc_buffer(uint64_t, uint64_t, uint64_t *);
bool vive_aac_layout_flush(uint64_t);
bool vive_aac_layout_close(uint64_t);
bool vive_aac_layout_init(uint64_t, uint64_t *);
#endif
