/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_SPEEX_H
#define VIVE_OGG_SPEEX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_ogg_spx_allocate(uint64_t context, uint64_t *address);
bool ff_vive_ogg_spx_classify(uint64_t context);
bool ff_vive_ogg_spx_rate(uint64_t context, uint64_t rate);
bool ff_vive_ogg_spx_layout(uint64_t context, uint64_t channels);
bool ff_vive_ogg_spx_size(uint64_t context, uint64_t size);
bool ff_vive_ogg_spx_extra(uint64_t context, const uint8_t *data, size_t size, uint64_t *status);
bool ff_vive_ogg_spx_clock(uint64_t context, uint64_t rate);
bool ff_vive_ogg_spx_comment(uint64_t context, const uint8_t *data, size_t size);
bool ff_vive_ogg_spx_sequence(uint64_t context, uint64_t value);
bool ff_vive_ogg_spx_warning(uint64_t context, uint64_t kind, uint64_t a, uint64_t b);

bool vive_ogg_speex_read(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *);
bool vive_ogg_speex_timing(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                           uint64_t *);
#endif
