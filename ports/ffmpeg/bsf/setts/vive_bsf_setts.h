/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_BSF_SETTS_H
#define VIVE_BSF_SETTS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_bsf_setts_prepare(uint64_t ctx, uint64_t job, uint64_t has_pts,
                            uint64_t has_dts, uint64_t oom, uint64_t *status);
bool vive_bsf_setts_config(uint8_t *vars, size_t size, uint64_t big,
                           uint64_t sn, uint64_t sd, uint64_t on, uint64_t od,
                           uint64_t requested_num, uint64_t requested_den,
                           uint64_t prescale, uint64_t rate,
                           uint64_t *dn, uint64_t *dd, uint64_t *user, uint64_t *pre);
bool vive_bsf_setts_packet(uint64_t ctx, uint64_t out, uint64_t current,
                           uint64_t prev_in, uint64_t prev_out, uint8_t *vars,
                           size_t size, uint64_t big, uint64_t frame, uint64_t user,
                           uint64_t pre, uint64_t sn, uint64_t sd, uint64_t dn,
                           uint64_t dd, uint64_t again, uint64_t eof,
                           uint64_t *status, uint64_t *next_frame);

bool ff_vive_setts_allocate(uint64_t, uint64_t *);
bool ff_vive_setts_parse(uint64_t, uint64_t, uint64_t *);
bool ff_vive_setts_receive(uint64_t, uint64_t, uint64_t *);
bool ff_vive_setts_occupied(uint64_t, uint64_t *);
bool ff_vive_setts_move(uint64_t, uint64_t);
bool ff_vive_setts_position(uint64_t, uint64_t *);
bool ff_vive_setts_timestamps(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_setts_expressions(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_setts_evaluate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_setts_llrint(uint64_t, uint64_t *);
bool ff_vive_setts_unref(uint64_t);
bool ff_vive_setts_reference(uint64_t, uint64_t, uint64_t *);
bool ff_vive_setts_stamp(uint64_t, uint64_t, uint64_t, uint64_t);

#endif
