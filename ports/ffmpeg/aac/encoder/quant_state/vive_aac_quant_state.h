/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_ENCODER_QUANT_STATE_H
#define VIVE_AAC_ENCODER_QUANT_STATE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "vive_aac_quant_metrics.h"
bool vive_aacq_nextbands(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aacq_unlink_band(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aacq_remove_allowed(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aacq_replace_allowed(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aacq_cache_reset(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_aacq_cache_cost(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacq_evaluate(uint64_t, uint8_t *, size_t, uint64_t *);
#endif
