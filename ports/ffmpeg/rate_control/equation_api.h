/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_RC_EQUATION_API_H
#define VIVE_FFMPEG_RC_EQUATION_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rc_quant_ratio(uint64_t entry, uint64_t value, uint64_t inverse, uint64_t *result);
bool vive_rc_equation(uint8_t *values, size_t bytes, uint64_t owner, uint64_t entry,
                      uint64_t rate, uint64_t frame, uint64_t big, uint64_t *result);
#endif
bool vreq_tex(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vreq_picture(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                  uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vreq_settings(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vreq_history(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vreq_evaluate(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vreq_sum_read(uint64_t, uint64_t *);
bool vreq_sum_write(uint64_t, uint64_t);
bool vreq_override(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vreq_policy(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vreq_report(uint64_t, uint64_t);
#endif
