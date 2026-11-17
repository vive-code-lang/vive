/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LCEVC_PARSER_H
#define VIVE_LCEVC_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_lcep_profile(uint64_t, uint64_t, uint64_t);
bool ff_vive_lcep_format(uint64_t, uint64_t, uint64_t);
bool ff_vive_lcep_size(uint64_t, uint64_t, uint64_t);
bool ff_vive_lcep_configure(uint64_t, uint64_t, uint64_t);
bool ff_vive_lcep_boundary(uint64_t, uint64_t *);
bool ff_vive_lcep_combine(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_lcep_defaults(uint64_t);
bool ff_vive_lcep_split(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_lcep_kind(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lcep_key(uint64_t);
bool ff_vive_lcep_unit(uint64_t, uint64_t);
bool ff_vive_lcep_output(uint64_t, uint64_t);

bool vive_lcevc_frame_end(const uint8_t *, size_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *);
bool vive_lcevc_metadata(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t *);
bool vive_lcevc_parser(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t *);
#endif
