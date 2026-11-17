/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_DECODE_H
#define VIVE_HEVC_DECODE_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_hevc_copy_rpu(const uint8_t *nal, size_t size, uint8_t *out, size_t capacity);
bool vive_hevc_setup_index(uint64_t job, uint64_t *index);
bool vive_hevc_receive(uint64_t job, uint64_t *status);

bool ff_vive_hdecode_active(uint64_t, uint64_t *);
bool ff_vive_hdecode_begin(uint64_t, uint64_t *);
bool ff_vive_hdecode_capabilities(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hdecode_clear_layer(uint64_t, uint64_t);
bool ff_vive_hdecode_end_frame(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hdecode_enter_layer(uint64_t, uint64_t);
bool ff_vive_hdecode_eos(uint64_t, uint64_t);
bool ff_vive_hdecode_errors(uint64_t *, uint64_t *);
bool ff_vive_hdecode_slice_byte(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hdecode_first_type(uint64_t, uint64_t *);
bool ff_vive_hdecode_frame_present(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hdecode_hw_parameters(uint64_t, uint64_t *);
bool ff_vive_hdecode_invalidate_slice(uint64_t);
bool ff_vive_hdecode_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hdecode_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_hdecode_map(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hdecode_nal(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hdecode_pps(uint64_t, uint64_t *);
bool ff_vive_hdecode_recovery(uint64_t);
bool ff_vive_hdecode_report(uint64_t, uint64_t);
bool ff_vive_hdecode_rpu_copy(uint64_t, uint64_t);
bool ff_vive_hdecode_rpu_drop(uint64_t);
bool ff_vive_hdecode_rpu_parse(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hdecode_rpu_present(uint64_t, uint64_t *);
bool ff_vive_hdecode_rpu_storage(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hdecode_sei(uint64_t, uint64_t *);
bool ff_vive_hdecode_select(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hdecode_skip(uint64_t, uint64_t *);
bool ff_vive_hdecode_slice_data(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hdecode_slice_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hdecode_slice_header(uint64_t, uint64_t *);
bool ff_vive_hdecode_split(uint64_t, uint64_t *);
bool ff_vive_hdecode_sps(uint64_t, uint64_t *);
bool ff_vive_hdecode_start_frame(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hdecode_threaded(uint64_t, uint64_t *);
bool ff_vive_hdecode_vps(uint64_t, uint64_t *);
bool ff_vive_hreceive_apply_configuration(uint64_t, uint64_t *);
bool ff_vive_hreceive_apply_extra(uint64_t, uint64_t *);
bool ff_vive_hreceive_begin(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hreceive_configuration(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hreceive_configuration_note(uint64_t, uint64_t);
bool ff_vive_hreceive_drain(uint64_t, uint64_t *);
bool ff_vive_hreceive_draining(uint64_t, uint64_t *);
bool ff_vive_hreceive_dts(uint64_t);
bool ff_vive_hreceive_extra(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hreceive_grain(uint64_t, uint64_t *);
bool ff_vive_hreceive_input(uint64_t, uint64_t *);
bool ff_vive_hreceive_remove_grain(uint64_t);
bool ff_vive_hreceive_take(uint64_t, uint64_t *);
#endif
