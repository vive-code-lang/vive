/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVFILTER_SETTB_H
#define VIVE_AVFILTER_SETTB_H
#include <stdbool.h>
#include <stdint.h>

bool vive_settb_pts(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_settb_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_settb_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_settb_geometry(uint64_t);
bool ff_vive_settb_variable(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_settb_evaluate(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_settb_rational(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_settb_configured(uint64_t, uint64_t, uint64_t);
bool ff_vive_settb_expression_error(uint64_t);
bool ff_vive_settb_ratio_error(uint64_t, uint64_t, uint64_t);
bool ff_vive_settb_backwards(uint64_t, uint64_t *);
bool ff_vive_settb_stop(uint64_t, uint64_t);
bool ff_vive_settb_take(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_settb_fields(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_settb_trace(uint64_t, uint64_t, uint64_t);
bool ff_vive_settb_stamp(uint64_t, uint64_t, uint64_t);
bool ff_vive_settb_send(uint64_t, uint64_t, uint64_t *);
bool ff_vive_settb_release(uint64_t);
bool ff_vive_settb_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_settb_eof(uint64_t, uint64_t, uint64_t);
bool ff_vive_settb_wanted(uint64_t, uint64_t *);
bool ff_vive_settb_request(uint64_t);
#endif
