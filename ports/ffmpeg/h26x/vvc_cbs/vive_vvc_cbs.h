/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CBS_H
#define VIVE_VVC_CBS_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_vvcs_open_bits(uint64_t, uint64_t *);
bool ff_vive_vvcs_allocate_content(uint64_t, uint64_t *);
bool ff_vive_vvcs_syntax(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvcs_unimplemented_write(uint64_t);
bool ff_vive_vvcs_acquire(uint64_t, uint64_t *);
bool ff_vive_vvcs_parameter_id(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvcs_sps_changed(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvcs_pps_parent(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvcs_drop_parameter(uint64_t, uint64_t, uint64_t);
bool ff_vive_vvcs_store_parameter(uint64_t, uint64_t, uint64_t);
bool ff_vive_vvcs_store_picture(uint64_t, uint64_t);
bool ff_vive_vvcs_slice_flags(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vvcs_more_data(uint64_t, uint64_t *);
bool ff_vive_vvcs_position(uint64_t, uint64_t *);
bool ff_vive_vvcs_retain_picture(uint64_t);
bool ff_vive_vvcs_attach_picture(uint64_t, uint64_t *);
bool ff_vive_vvcs_attach_pps(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvcs_attach_sps(uint64_t, uint64_t);
bool ff_vive_vvcs_slice_sizes(uint64_t, uint64_t, uint64_t);
bool ff_vive_vvcs_retain_data(uint64_t);
bool ff_vive_vvcs_payload_at(uint64_t, uint64_t, uint64_t);
bool ff_vive_vvcs_write_data(uint64_t, uint64_t *);
bool ff_vive_vvcs_clear_picture(uint64_t);
bool ff_vive_vvcs_close_rbsp(uint64_t);
bool ff_vive_vvcs_drop_slice_data(uint64_t);
bool ff_vive_vvcs_drop_slice_ref(uint64_t, uint64_t);
bool ff_vive_vvcs_free_messages(uint64_t);

bool vive_vvcs_kind(uint64_t, uint64_t *, uint64_t *);
bool vive_vvcs_unit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvcs_free_unit(uint64_t, uint64_t);
bool vive_vvcs_reset(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
