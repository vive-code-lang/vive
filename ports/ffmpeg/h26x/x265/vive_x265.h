/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_X265_H
#define VIVE_FFMPEG_X265_H
#include "vive_x265_config.h"

bool vive_x265_frame(uint64_t job, uint64_t *result);
bool vive_x265_copy_nal(uint8_t *dst, size_t dst_bytes, const uint8_t *src, size_t src_bytes, uint64_t at);
bool vive_x265_close(uint64_t ctx);
bool vive_x265_roi_rectangle(uint8_t *offsets, size_t offsets_bytes, uint64_t cols, uint64_t rows,
                             uint64_t block, uint64_t left, uint64_t top, uint64_t right, uint64_t bottom,
                             uint64_t num, uint64_t den, uint64_t qp, uint64_t big);
bool vive_x265_formats(uint64_t job, uint64_t pixels, uint64_t external, uint64_t *result);

bool ff_vive_x265_frame_begin(uint64_t job, uint64_t *ctx, uint64_t *input, uint64_t *copy, uint64_t *invalid,
                              uint64_t *nomem, uint64_t *invaliddata, uint64_t *external);
bool ff_vive_x265_encode(uint64_t job, uint64_t input, uint64_t *status, uint64_t *count);
bool ff_vive_x265_nal(uint64_t job, uint64_t i, uint64_t *bytes, uint64_t *kind);
bool ff_vive_x265_packet_buffer(uint64_t job, uint64_t size, uint64_t *status);
bool ff_vive_x265_write_nal(uint64_t job, uint64_t i, uint64_t at);
bool ff_vive_x265_key(uint64_t job);
bool ff_vive_x265_output(uint64_t job, uint64_t *pts, uint64_t *dts, uint64_t *slice, uint64_t *modern,
                         uint64_t *oldchar, uint64_t *qp, uint64_t *tag);
bool ff_vive_x265_time(uint64_t job, uint64_t pts, uint64_t dts);
bool ff_vive_x265_disposable(uint64_t job);
bool ff_vive_x265_stats(uint64_t job, uint64_t quality, uint64_t type);
bool ff_vive_x265_duration(uint64_t job, uint64_t slot);
bool ff_vive_x265_move_opaque(uint64_t job, uint64_t slot);
bool ff_vive_x265_got(uint64_t job);
bool ff_vive_x265_output_error(uint64_t job, uint64_t event);
bool ff_vive_x265_record_count(uint64_t ctx, uint64_t *count);
bool ff_vive_x265_record_used(uint64_t ctx, uint64_t index, uint64_t *used);
bool ff_vive_x265_records_grow(uint64_t ctx, uint64_t count, uint64_t add, uint64_t *allocated);
bool ff_vive_x265_record_claim(uint64_t ctx, uint64_t index);
bool ff_vive_x265_record_release(uint64_t ctx, uint64_t index);
bool ff_vive_x265_close_state(uint64_t ctx, uint64_t *open);
bool ff_vive_x265_free_parameters(uint64_t ctx);
bool ff_vive_x265_free_sei_storage(uint64_t ctx);
bool ff_vive_x265_free_records(uint64_t ctx);
bool ff_vive_x265_close_encoder(uint64_t ctx);
bool ff_vive_x265_close_dovi(uint64_t ctx);
bool ff_vive_x265_roi_settings(uint64_t job, uint64_t *present, uint64_t *aq, uint64_t *warned, uint64_t *qg);
bool ff_vive_x265_roi_info(uint64_t job, uint64_t *bytes, uint64_t *width, uint64_t *height, uint64_t *depth);
bool ff_vive_x265_roi_layout(uint64_t job, uint64_t *stride, uint64_t *fields, uint64_t *available);
bool ff_vive_x265_roi_allocate(uint64_t job, uint64_t count, uint64_t *ok);
bool ff_vive_x265_roi_values(uint64_t job, uint64_t at, uint64_t *left, uint64_t *top, uint64_t *right,
                             uint64_t *bottom, uint64_t *num, uint64_t *den);
bool ff_vive_x265_roi_paint(uint64_t job, uint64_t cols, uint64_t rows, uint64_t block, uint64_t left,
                            uint64_t top, uint64_t right, uint64_t bottom, uint64_t num, uint64_t den,
                            uint64_t qp);
bool ff_vive_x265_free_offsets(uint64_t job);
bool ff_vive_x265_warn_roi(uint64_t job);
bool ff_vive_x265_note(uint64_t job, uint64_t kind);
bool ff_vive_x265_input_state(uint64_t job, uint64_t *ctx, uint64_t *components, uint64_t *forced,
                              uint64_t *type, uint64_t *copy, uint64_t *cc, uint64_t *udu, uint64_t *dovi);
bool ff_vive_x265_input_plane(uint64_t job, uint64_t i);
bool ff_vive_x265_input_timing(uint64_t job, uint64_t type);
bool ff_vive_x265_save_duration(uint64_t job, uint64_t slot);
bool ff_vive_x265_save_opaque(uint64_t job, uint64_t slot, uint64_t *status);
bool ff_vive_x265_input_user(uint64_t job, uint64_t slot);
bool ff_vive_x265_caption(uint64_t job, uint64_t *status, uint64_t *data, uint64_t *bytes);
bool ff_vive_x265_reserve_payload(uint64_t job, uint64_t count, uint64_t *ok);
bool ff_vive_x265_side_count(uint64_t job, uint64_t *count);
bool ff_vive_x265_user_data(uint64_t job, uint64_t index, uint64_t *matches, uint64_t *data, uint64_t *bytes);
bool ff_vive_x265_duplicate(uint64_t data, uint64_t bytes, uint64_t *copy);
bool ff_vive_x265_free(uint64_t data);
bool ff_vive_x265_payload(uint64_t job, uint64_t at, uint64_t data, uint64_t bytes, uint64_t registered);
bool ff_vive_x265_payload_count(uint64_t job, uint64_t *count);
bool ff_vive_x265_free_payload(uint64_t job, uint64_t index);
bool ff_vive_x265_rpu_data(uint64_t job, uint64_t *side);
bool ff_vive_x265_rpu(uint64_t job, uint64_t side, uint64_t *status);
bool ff_vive_x265_free_rpu(uint64_t job);
bool ff_vive_x265_input_owner(uint64_t job, uint64_t *ctx, uint64_t *tag);
bool ff_vive_x265_reset_input(uint64_t job);
bool ff_vive_x265_default_config(uint64_t job, uint64_t *status);
bool ff_vive_x265_depth(uint64_t depth, uint64_t *present);
bool ff_vive_x265_publish_formats(uint64_t job, uint64_t depth);

#endif
