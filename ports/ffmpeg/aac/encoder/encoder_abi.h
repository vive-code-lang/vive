/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_ENCODER_ABI_H
#define VIVE_AAC_ENCODER_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_aace_put(uint64_t, uint64_t, uint64_t);
bool ff_vive_aace_count(uint64_t, uint64_t *);
bool ff_vive_aace_scale_at(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_aace_scale_code(uint64_t, uint64_t);
bool ff_vive_aace_pulse_at(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_aace_band_setup(uint64_t);
bool ff_vive_aace_band_group(uint64_t, uint64_t, uint64_t);
bool ff_vive_aace_quantize(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_aace_channel_ics(uint64_t);
bool ff_vive_aace_channel_bands(uint64_t);
bool ff_vive_aace_channel_scales(uint64_t);
bool ff_vive_aace_channel_pulse(uint64_t);
bool ff_vive_aace_channel_tns(uint64_t);
bool ff_vive_aace_channel_spectrum(uint64_t);
bool vive_aace_ics(uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t);
bool vive_aace_ms(uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t);
bool vive_aace_band_info(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t);
bool vive_aace_scales(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t);
bool vive_aace_pulse(uint64_t, uint64_t, uint64_t);
bool vive_aace_spectrum(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t);
bool vive_aace_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aace_fill(uint64_t, const uint8_t *, size_t);
bool vive_aace_groups(uint64_t, uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_aace_ms_mode(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);
#include "window_abi.h"
#include "frame_abi.h"
#include "config_abi.h"
#endif
