/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_TWOLOOP_H
#define VIVE_AAC_TWOLOOP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_aac_twoloop_search(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_twoloop_peak(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_twoloop_form(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_twoloop_minsf(uint64_t, uint64_t *);
bool vive_aac_twoloop_rate(uint64_t, uint8_t *, size_t, uint8_t *, size_t,
                           const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *, uint64_t *);
bool vive_aac_twoloop_measure(uint64_t, uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#else
bool ff_vive_aactl_book(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aactl_can_pns(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aactl_cost(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_aactl_delta(uint64_t, uint64_t *);
bool ff_vive_aactl_get_book(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aactl_group(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aactl_measure_pass(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_aactl_offset(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aactl_prepare_search(uint64_t);
bool ff_vive_aactl_psy(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_aactl_quality(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_aactl_rate(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_aactl_rate_pass(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_aactl_scale(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aactl_set_book(uint64_t, uint64_t, uint64_t);
bool ff_vive_aactl_set_cutoff(uint64_t, uint64_t);
bool ff_vive_aactl_set_scale(uint64_t, uint64_t, uint64_t);
bool ff_vive_aactl_set_zero(uint64_t, uint64_t, uint64_t);
bool ff_vive_aactl_width(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aactl_window_form(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aactl_window_peak(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aactl_zero(uint64_t, uint64_t, uint64_t *);
#endif
#endif
