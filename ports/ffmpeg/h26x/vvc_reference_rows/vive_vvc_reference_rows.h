/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_REFERENCE_ROWS_H
#define VIVE_VVC_REFERENCE_ROWS_H
#include <stdbool.h>
#include <stdint.h>
bool ff_vcrw_ctu(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vcrw_clear_dmvr(uint64_t);
bool ff_vcrw_clear_rows(uint64_t, uint64_t, uint64_t);
bool ff_vcrw_dmvr(uint64_t, uint64_t);
bool ff_vcrw_complete(uint64_t);
bool ff_vcrw_description(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vcrw_motion_kind(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vcrw_region(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vcrw_partitions(uint64_t, uint64_t *, uint64_t *);
bool ff_vcrw_wedge(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vcrw_motion(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vcrw_vector(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vcrw_ref(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vcrw_picture(uint64_t, uint64_t *, uint64_t *);
bool ff_vcrw_scaling(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vcrw_prior(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vcrw_record(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vcrw_requirement(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vcrw_add_listener(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool vive_vcrw_unscaled(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcrw_component(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcrw_collect(uint64_t, uint64_t);
bool vive_vcrw_schedule(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
