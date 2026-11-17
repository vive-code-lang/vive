/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SEPARATE_H
#define VIVE_SEPARATE_H
#include <stdbool.h>
#include <stdint.h>

bool vive_separate_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_separate_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_separate_uninit(uint64_t);
bool vive_separate_rows_within(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_separatefields_ack(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_separatefields_backward(uint64_t, uint64_t *);
bool ff_vive_separatefields_clone(uint64_t, uint64_t *);
bool ff_vive_separatefields_close(uint64_t, uint64_t, uint64_t);
bool ff_vive_separatefields_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_separatefields_consume(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_separatefields_fields(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_separatefields_header(uint64_t, uint64_t, uint64_t);
bool ff_vive_separatefields_odd(uint64_t);
bool ff_vive_separatefields_project(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_separatefields_pts(uint64_t, uint64_t);
bool ff_vive_separatefields_release(uint64_t);
bool ff_vive_separatefields_request(uint64_t);
bool ff_vive_separatefields_row(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_separatefields_send(uint64_t, uint64_t, uint64_t *);
bool ff_vive_separatefields_stop(uint64_t, uint64_t);
bool ff_vive_separatefields_store(uint64_t, uint64_t);
bool ff_vive_separatefields_take(uint64_t, uint64_t *);
bool ff_vive_separatefields_wanted(uint64_t, uint64_t *);
#endif
