/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_DECODER_OUTPUT_H
#define VIVE_AVC_DECODER_OUTPUT_H
#include <stdbool.h>
#include <stdint.h>
bool vdco_quant_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vdco_allocate_params(uint64_t, uint64_t, uint64_t *);
bool vdco_quant_header(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdco_scale_at(uint64_t, uint64_t, uint64_t *);
bool vdco_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdco_frame_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vdco_frame_ref(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vdco_copy_props(uint64_t, uint64_t, uint64_t *);
bool vdco_merge_errors(uint64_t, uint64_t);
bool vdco_set_stereo(uint64_t);
bool vdco_set_key(uint64_t);
bool vdco_output_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                       uint64_t *, uint64_t *, uint64_t *);
bool vdco_release_frame(uint64_t);
bool vdco_remove_grain(uint64_t);
bool vdco_picture_recovered(uint64_t, uint64_t *);
bool vdco_field_message(uint64_t, uint64_t);
bool vdco_field_extent(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vdco_field_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdco_copy_image(uint64_t, uint64_t, uint64_t);
bool vdco_report_frame(uint64_t, uint64_t);
bool vdco_did_output(uint64_t);
bool vdco_got_frame(uint64_t, uint64_t *);
bool vdco_start_drain(uint64_t);
bool vdco_queue_picture(uint64_t, uint64_t, uint64_t *);
bool vdco_write_queue(uint64_t, uint64_t, uint64_t);
bool vdco_queue_info(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vdco_recovery_state(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vdco_set_recovery(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_finish_output(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_drain_output(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#endif
