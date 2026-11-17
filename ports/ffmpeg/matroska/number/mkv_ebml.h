/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_EBML_H
#define VIVE_MKV_EBML_H
#include <stdbool.h>
#include <stdint.h>

bool vive_mkv_vint_prefix(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mkv_read_number(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_octet(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_io_status(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_vint_log(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
