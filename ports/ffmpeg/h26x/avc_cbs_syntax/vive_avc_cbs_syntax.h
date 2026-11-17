/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CBS_SYNTAX_H
#define VIVE_AVC_CBS_SYNTAX_H
#include <stdbool.h>
#include <stdint.h>

bool vive_avcs_allowed(uint64_t, uint64_t);
bool vive_avcs_header(uint64_t, uint64_t);
bool vive_avcs_trailing(uint64_t);
bool vive_avcs_aux(uint64_t, uint64_t, uint64_t);

bool ff_avcs_fixed(uint64_t h, uint64_t tag, uint64_t width, uint64_t expected);
bool ff_avcs_unsigned(uint64_t h, uint64_t tag, uint64_t width, uint64_t *out);
bool ff_avcs_cursor(uint64_t h, uint64_t *position);
bool ff_avcs_extension(uint64_t h, uint64_t *svc, uint64_t *avc3d);
bool ff_avcs_error(uint64_t h, uint64_t error, uint64_t value);
bool ff_avcs_heading(uint64_t h, uint64_t kind);
bool ff_avcs_sei_list(uint64_t h);
bool ff_avcs_filler_size(uint64_t h, uint64_t *count);
bool ff_avcs_peek(uint64_t h, uint64_t *byte);
bool ff_avcs_set_filler(uint64_t h, uint64_t count);
#endif
