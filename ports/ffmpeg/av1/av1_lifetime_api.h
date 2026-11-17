/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_LIFETIME_API_H
#define VIVE_AV1_LIFETIME_API_H
#include <stdint.h>
#include <stdbool.h>
bool vive_av1_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_close(uint64_t, uint64_t);
bool vive_av1_flush(uint64_t);
bool ff_vive_av1l_open(uint64_t codec, uint64_t *status);
bool ff_vive_av1l_select(uint64_t codec);
bool ff_vive_av1l_new(uint64_t codec, uint64_t *present);
bool ff_vive_av1l_point(uint64_t codec);
bool ff_vive_av1l_config(uint64_t codec, uint64_t *status);
bool ff_vive_av1l_header(uint64_t codec, uint64_t *present);
bool ff_vive_av1l_apply(uint64_t codec, uint64_t *status);
bool ff_vive_av1l_report(uint64_t codec, uint64_t reason);
bool ff_vive_av1l_fragment_reset(uint64_t codec);
bool ff_vive_av1l_dovi(uint64_t codec, uint64_t profile, uint64_t *size, uint64_t *needed);
bool ff_vive_av1l_dovi_load(uint64_t codec);
bool ff_vive_av1l_drop_frame(uint64_t codec, uint64_t index);
bool ff_vive_av1l_drop_coded(uint64_t codec);
bool ff_vive_av1l_discard(uint64_t codec, uint64_t *status);
bool ff_vive_av1l_queue_free(uint64_t codec);
bool ff_vive_av1l_close(uint64_t codec);
bool ff_vive_av1l_clear(uint64_t codec);
bool ff_vive_av1l_flush(uint64_t codec, uint64_t *hardware);
bool ff_vive_av1l_hw_flush(uint64_t codec);
#endif
