/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_REFS_H
#define VIVE_HEVC_REFS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_ref_flags(uint64_t, uint64_t, uint64_t *);
bool vive_hevc_ref_mark(uint64_t, uint64_t, uint64_t *);
bool vive_hevc_ref_ctb(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hevc_ref_locate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *);
bool vive_hevc_ref_clear(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_hevc_ref_flush(uint64_t, uint64_t, uint64_t);
bool vive_hevc_ref_neutral(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t);
bool vive_hevc_ref_output(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t *);
bool vive_hevc_slice_rpl(uint64_t);
bool vive_hevc_ref_new(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hevc_ref_missing(uint64_t, uint64_t, uint64_t, uint64_t *);

/* Typed native services used by the reference manager. */
bool ff_vive_halloc_alpha_frames(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_halloc_alpha_mode(uint64_t, uint64_t *);
bool ff_vive_halloc_at(uint64_t, uint64_t, uint64_t *);
bool ff_vive_halloc_base(uint64_t, uint64_t *);
bool ff_vive_halloc_capacity(uint64_t, uint64_t *);
bool ff_vive_halloc_ctb_count(uint64_t, uint64_t);
bool ff_vive_halloc_ctb_first(uint64_t, uint64_t);
bool ff_vive_halloc_ctb_shape(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_halloc_display_views(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_halloc_drop(uint64_t);
bool ff_vive_halloc_duplicate(uint64_t, uint64_t);
bool ff_vive_halloc_fields(uint64_t, uint64_t, uint64_t);
bool ff_vive_halloc_full(uint64_t);
bool ff_vive_halloc_hardware(uint64_t, uint64_t);
bool ff_vive_halloc_has_lcevc(uint64_t, uint64_t *);
bool ff_vive_halloc_lcevc(uint64_t, uint64_t);
bool ff_vive_halloc_list_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_halloc_list_pool(uint64_t, uint64_t);
bool ff_vive_halloc_list_storage(uint64_t, uint64_t, uint64_t);
bool ff_vive_halloc_missing_spec(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_halloc_motion(uint64_t, uint64_t);
bool ff_vive_halloc_output(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_halloc_parent_index(uint64_t, uint64_t *);
bool ff_vive_halloc_picture_buffer(uint64_t, uint64_t);
bool ff_vive_halloc_pps(uint64_t, uint64_t);
bool ff_vive_halloc_progress(uint64_t, uint64_t);
bool ff_vive_halloc_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_halloc_report(uint64_t);
bool ff_vive_halloc_set_missing(uint64_t, uint64_t);
bool ff_vive_halloc_set_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_halloc_stereo(uint64_t, uint64_t);
bool ff_vive_halloc_structure(uint64_t, uint64_t *);
bool ff_vive_halloc_view(uint64_t, uint64_t);
bool ff_vive_halloc_view_spec(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hdpb_emit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hdpb_flags(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hdpb_layer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hdpb_log(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hdpb_release(uint64_t, uint64_t, uint64_t);
bool ff_vive_hdpb_slot(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hplanes_alpha_layout(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hplanes_bind(uint64_t, uint64_t);
bool ff_vive_hplanes_buffer(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hplanes_fill(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hplanes_plane(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hplanes_replace(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hplanes_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hplanes_subsampling(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hrpl_bind(uint64_t, uint64_t);
bool ff_vive_hrpl_clear(uint64_t, uint64_t);
bool ff_vive_hrpl_collocate(uint64_t, uint64_t, uint64_t);
bool ff_vive_hrpl_copy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hrpl_ctb(uint64_t, uint64_t, uint64_t);
bool ff_vive_hrpl_current(uint64_t, uint64_t, uint64_t);
bool ff_vive_hrpl_empty(uint64_t);
bool ff_vive_hrpl_invalid(uint64_t);
bool ff_vive_hrpl_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hrpl_length(uint64_t, uint64_t, uint64_t);
bool ff_vive_hrpl_modification(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrpl_selection(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hrpl_sizes(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hrpl_spec(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hrps_append(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hrps_base(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hrps_capacities(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hrps_clear_missing(uint64_t);
bool ff_vive_hrps_corrupt(uint64_t);
bool ff_vive_hrps_delta(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrps_list_size(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrps_long(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hrps_lookup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hrps_make_missing(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrps_mark(uint64_t, uint64_t);
bool ff_vive_hrps_reset_list(uint64_t, uint64_t);
bool ff_vive_hrps_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hrps_slot(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrps_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hrps_unref(uint64_t);

#endif
