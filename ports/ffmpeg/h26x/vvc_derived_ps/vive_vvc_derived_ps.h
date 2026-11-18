/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DERIVED_PS_H
#define VIVE_VVC_DERIVED_PS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_ps_weights(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, uint8_t *p6, size_t n6, uint8_t *p7, size_t n7, uint8_t *p8, size_t n8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13);
bool vive_vvc_ps_boundaries(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_vvc_ps_weight_table(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4);
bool vive_vvc_ps_frame(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_vvc_ps_release(uint64_t x0, uint64_t x1);
bool ff_vive_vph_alf(uint64_t, uint64_t);
bool ff_vive_vph_bank_length(uint64_t, uint64_t *);
bool ff_vive_vph_bind(uint64_t);
bool ff_vive_vph_boundary(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vph_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vph_lmcs(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vph_modes(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vph_picture(uint64_t, uint64_t, uint64_t);
bool ff_vive_vph_pps(uint64_t, uint64_t *);
bool ff_vive_vph_raw(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vph_recover_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vph_recovery(uint64_t, uint64_t);
bool ff_vive_vph_reserved(uint64_t);
bool ff_vive_vph_scaling(uint64_t, uint64_t);
bool ff_vive_vph_set_recover(uint64_t, uint64_t);
bool ff_vive_vph_slots(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vph_sps(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vph_unref(uint64_t, uint64_t, uint64_t);
bool ff_vive_vph_weights(uint64_t);
bool ff_vive_vph_weights_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vph_weights_list(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
