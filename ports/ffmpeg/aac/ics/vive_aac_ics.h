/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_ICS_H
#define VIVE_AAC_ICS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_ics_table(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_ics_decode(uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_aac_info_get(uint64_t, uint64_t, uint64_t *);
bool ff_aac_info_note(uint64_t, uint64_t);
bool ff_aac_info_strict(uint64_t, uint64_t *);
bool ff_aac_info_sequence(uint64_t, uint64_t);
bool ff_aac_info_reset_sequence(uint64_t);
bool ff_aac_info_shape(uint64_t, uint64_t);
bool ff_aac_info_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_aac_info_geometry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *);
bool ff_aac_info_predictor(uint64_t, uint64_t, uint64_t);
bool ff_aac_info_main_prediction(uint64_t);
bool ff_aac_info_ltp_flag(uint64_t, uint64_t);
bool ff_aac_info_ltp_read(uint64_t);
bool ff_aac_info_limits(uint64_t, uint64_t *, uint64_t *);
bool ff_aac_info_clear_bands(uint64_t);
#endif
