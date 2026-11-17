/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OAL_H
#define VIVE_OAL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_oal_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_oal_close(uint64_t);
bool ff_oal_config(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_oal_count(uint64_t, uint64_t *, uint64_t *);
bool ff_oal_discard(uint64_t);
bool ff_oal_names(uint64_t *);
bool ff_oal_open(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_oal_options(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_oal_read(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_oal_show(uint64_t, uint64_t, uint64_t *);
bool ff_oal_start(uint64_t, uint64_t *);
bool ff_oal_stop(uint64_t);
bool ff_oal_stream(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_oal_wait(void);
bool vive_oal_format(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_oal_input_close(uint64_t x0, uint64_t *result);
bool vive_oal_input_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_oal_input_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
#endif
