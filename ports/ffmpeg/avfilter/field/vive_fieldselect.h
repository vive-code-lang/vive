/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIELDSELECT_H
#define VIVE_FIELDSELECT_H
#include <stdbool.h>
#include <stdint.h>

bool vive_fieldselect_config(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_fieldselect_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_fieldselect_rows_within(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_fieldselect_configure(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_fieldselect_header(uint64_t, uint64_t, uint64_t);
bool ff_vive_fieldselect_row(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_fieldselect_project(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_fieldselect_release(uint64_t);
bool ff_vive_fieldselect_send(uint64_t, uint64_t, uint64_t *);
#endif
