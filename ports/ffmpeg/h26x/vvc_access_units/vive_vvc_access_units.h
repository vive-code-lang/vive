/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_ACCESS_UNITS_H
#define VIVE_VVC_ACCESS_UNITS_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_vau_reset(uint64_t);
bool ff_vive_vau_read(uint64_t, uint64_t *);
bool ff_vive_vau_bad_packet(uint64_t);
bool ff_vive_vau_count(uint64_t, uint64_t *);
bool ff_vive_vau_select(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vau_eos(uint64_t);
bool ff_vive_vau_temporal(uint64_t, uint64_t);
bool ff_vive_vau_multilayer(uint64_t);
bool ff_vive_vau_aps(uint64_t, uint64_t *);
bool ff_vive_vau_suffix(uint64_t);
bool ff_vive_vau_bad_unit(uint64_t, uint64_t);
bool ff_vive_vau_has_ref(uint64_t, uint64_t *);
bool ff_vive_vau_report(uint64_t);
bool ff_vive_vau_slices(uint64_t, uint64_t *);
bool ff_vive_vau_reserve(uint64_t, uint64_t *);
bool ff_vive_vau_slice(uint64_t, uint64_t);
bool ff_vive_vau_frame_ps(uint64_t, uint64_t *);
bool ff_vive_vau_setup(uint64_t, uint64_t *);
bool ff_vive_vau_dimensions(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vau_coded(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vau_formats(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vau_format(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vau_crop(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vau_display(uint64_t, uint64_t, uint64_t);
bool ff_vive_vau_header(uint64_t, uint64_t *);
bool ff_vive_vau_first_picture(uint64_t, uint64_t *);
bool ff_vive_vau_intra(uint64_t, uint64_t *);
bool ff_vive_vau_rpl(uint64_t, uint64_t *);
bool ff_vive_vau_bad_rpl(uint64_t);
bool ff_vive_vau_missing_first(uint64_t);
bool ff_vive_vau_symmetric(uint64_t);
bool ff_vive_vau_entries(uint64_t, uint64_t *);
bool ff_vive_vau_hardware(uint64_t, uint64_t *);
bool ff_vive_vau_hw_start(uint64_t, uint64_t *);
bool ff_vive_vau_hw_slice(uint64_t, uint64_t *);
bool ff_vive_vau_commit(uint64_t, uint64_t);
bool vive_vvc_access_unit(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
