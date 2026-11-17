/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_EXTENSIONS_H
#define VIVE_AAC_EXTENSIONS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_ext_faac(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_aac_ext_payload(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool ff_aac_ext_read(uint64_t job, uint64_t width, uint64_t *bits);
bool ff_aac_ext_skip(uint64_t job, uint64_t width);
bool ff_aac_ext_trace(uint64_t job, uint64_t kind, uint64_t count);
bool ff_aac_ext_pce(uint64_t job, uint64_t tag);
bool ff_aac_ext_exclude(uint64_t job, uint64_t channel, uint64_t flag);
bool ff_aac_ext_bands(uint64_t job, uint64_t extra, uint64_t interpolation);
bool ff_aac_ext_top(uint64_t job, uint64_t band, uint64_t value);
bool ff_aac_ext_reference(uint64_t job, uint64_t level);
bool ff_aac_ext_gain(uint64_t job, uint64_t band, uint64_t sign, uint64_t magnitude);
bool ff_aac_ext_text(uint64_t job);
bool ff_aac_ext_delay(uint64_t job);
bool ff_aac_ext_config(uint64_t job, uint64_t *short_frame, uint64_t *sbr, uint64_t *ps, uint64_t *locked, uint64_t *trial, uint64_t *channels);
bool ff_aac_ext_profile(uint64_t job, uint64_t stereo);
bool ff_aac_ext_decode_sbr(uint64_t job, uint64_t crc, uint64_t count);
bool ff_aac_ext_message(uint64_t job, uint64_t code);
#endif
