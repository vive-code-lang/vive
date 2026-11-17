/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_FRAME_OUTPUT_H
#define VIVE_VVC_FRAME_OUTPUT_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_vpic_tid0(uint64_t);
bool ff_vive_vpic_unit_kind(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpic_prefix(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpic_new_ref(uint64_t, uint64_t *);
bool ff_vive_vpic_side_data(uint64_t, uint64_t *);
bool ff_vive_vpic_grain_presence(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vpic_flag_grain(uint64_t, uint64_t);
bool ff_vive_vpic_h274_supported(uint64_t, uint64_t *);
bool ff_vive_vpic_grain_available(uint64_t, uint64_t *);
bool ff_vive_vpic_warn(uint64_t);
bool ff_vive_vpic_grain_geometry(uint64_t);
bool ff_vive_vpic_grain_storage(uint64_t, uint64_t *);
bool ff_vive_vpic_grain_props(uint64_t, uint64_t *);
bool ff_vive_vpic_bump(uint64_t);
bool ff_vive_vpic_clear_output(uint64_t);
bool ff_vive_vpic_output(uint64_t, uint64_t *);
bool ff_vive_vpic_rpl(uint64_t, uint64_t *);
bool ff_vive_vpic_thread(uint64_t, uint64_t *);
bool ff_vive_vpic_has_ref(uint64_t, uint64_t *);
bool ff_vive_vpic_unref(uint64_t);
bool ff_vive_vpic_clear_ref(uint64_t);
bool ff_vive_vpic_select_grain(uint64_t, uint64_t *);
bool ff_vive_vpic_draw_h274(uint64_t, uint64_t *);
bool ff_vive_vpic_draw_aom(uint64_t, uint64_t *);
bool ff_vive_vpic_bad_grain(uint64_t);
bool ff_vive_vpic_digest_init(uint64_t, uint64_t *);
bool ff_vive_vpic_verify(uint64_t, uint64_t *);
bool ff_vive_vpic_log_digest(uint64_t, uint64_t);
bool vive_vvc_begin_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_finish_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
