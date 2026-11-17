/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_FRAME_CONTEXT_H
#define VIVE_VVC_FRAME_CONTEXT_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_vfc_new_output(uint64_t, uint64_t *);
bool ff_vive_vfc_new_frame(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vfc_new_unit_pool(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vfc_slices(uint64_t);
bool ff_vive_vfc_drop_pool(uint64_t, uint64_t);
bool ff_vive_vfc_unref(uint64_t, uint64_t);
bool ff_vive_vfc_drop_frames(uint64_t, uint64_t);
bool ff_vive_vfc_thread(uint64_t);
bool ff_vive_vfc_tables(uint64_t);
bool ff_vive_vfc_output(uint64_t);
bool ff_vive_vfc_parameters(uint64_t);
bool ff_vive_vfc_sei(uint64_t);
bool ff_vive_vfc_prev(uint64_t, uint64_t);
bool ff_vive_vfc_has_ref(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vfc_copy_frame(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vfc_copy_ps(uint64_t, uint64_t);
bool ff_vive_vfc_grain(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vfc_set_grain(uint64_t, uint64_t, uint64_t);
bool ff_vive_vfc_copy_refs(uint64_t, uint64_t);
bool ff_vive_vfc_copy_fields(uint64_t, uint64_t);
bool ff_vive_vfc_copy_sei(uint64_t, uint64_t *);
bool ff_vive_vfc_clear_refs(uint64_t);
bool ff_vive_vfc_prepare_tables(uint64_t, uint64_t *);
bool ff_vive_vfc_dsp(uint64_t);
bool vive_vvc_context_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_context_close(uint64_t, uint64_t);
bool vive_vvc_context_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
