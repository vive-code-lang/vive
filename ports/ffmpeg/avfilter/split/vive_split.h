/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVFILTER_SPLIT_H
#define VIVE_AVFILTER_SPLIT_H
#include <stdbool.h>
#include <stdint.h>

bool vive_split_eof(uint64_t, uint64_t, uint64_t *);
bool vive_split_init(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_split_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_split_name(uint64_t, uint64_t *);
bool ff_vive_split_append(uint64_t, uint64_t, uint64_t *);
bool ff_vive_split_status(uint64_t, uint64_t, uint64_t *);
bool ff_vive_split_backward(uint64_t, uint64_t);
bool ff_vive_split_take(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_split_clone(uint64_t, uint64_t *);
bool ff_vive_split_send(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_split_free(uint64_t);
bool ff_vive_split_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_split_forward(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_split_wanted(uint64_t, uint64_t, uint64_t *);
bool ff_vive_split_request(uint64_t);
#endif
