/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AFGS1_H
#define VIVE_AFGS1_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include "scaling_abi.h"

bool vive_afgs1_parse(const uint8_t *, size_t, uint64_t job, uint64_t cap, uint64_t invalid, uint64_t *status);
bool vive_afgs1_format(const uint8_t *, size_t, uint64_t count, uint64_t flags, uint64_t subx, uint64_t suby, uint64_t native_big, uint64_t *depth);
bool vive_afgs1_attach(uint64_t job, uint64_t enabled, uint64_t nomem, uint64_t *status);
bool vive_afgs1_reset(uint64_t job);
bool vive_afgs1_apply(uint64_t job, uint64_t w, uint64_t h, uint64_t subx, uint64_t suby, uint64_t step, uint64_t depth, uint64_t invalid, uint64_t *status);

bool ff_vive_afgs1_enable(uint64_t, uint64_t);
bool ff_vive_afgs1_present(uint64_t, uint64_t, uint64_t *);
bool ff_vive_afgs1_drop(uint64_t, uint64_t);
bool ff_vive_afgs1_alloc(uint64_t, uint64_t *);
bool ff_vive_afgs1_free(uint64_t);
bool ff_vive_afgs1_store(uint64_t, uint64_t, uint64_t *);
bool ff_vive_afgs1_seed(uint64_t, uint64_t);
bool ff_vive_afgs1_dimensions(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_afgs1_colour(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_afgs1_limits(uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_afgs1_counts(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_afgs1_ar(uint64_t, uint64_t, uint64_t);
bool ff_vive_afgs1_coeff_y(uint64_t, uint64_t, uint64_t);
bool ff_vive_afgs1_coeff_uv(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_afgs1_shifts(uint64_t, uint64_t, uint64_t);
bool ff_vive_afgs1_mix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_afgs1_flags(uint64_t, uint64_t, uint64_t);
bool ff_vive_afgs1_attach_ref(uint64_t, uint64_t, uint64_t *);
bool ff_vive_afgs1_plane_counts(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_afgs1_copy_plane(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_afgs1_synth8(uint64_t, uint64_t *);
bool ff_vive_afgs1_synth_high(uint64_t, uint64_t, uint64_t *);
#endif
