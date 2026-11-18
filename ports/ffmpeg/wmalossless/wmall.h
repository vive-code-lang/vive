/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WMALLOSSLESS_H
#define VIVE_WMALLOSSLESS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_wmall_decode_frame(uint64_t job, const uint8_t *src, size_t src_size, uint64_t start,
    uint64_t limit, uint64_t samples, uint64_t prefix, uint64_t prefix_bits, uint64_t origin, uint64_t drc,
    uint64_t invalid, uint64_t *next, uint64_t *result);

bool vive_wmall_filter_history(uint64_t job, const uint8_t *totals, size_t totals_size, uint64_t channels,
    uint64_t samples, uint64_t order, uint64_t restart, uint64_t big, uint64_t *recent);

bool vive_wmall_stream_info(const uint8_t *extra, size_t extra_size, uint8_t *state, size_t state_size,
    uint64_t block_align, uint64_t rate, uint64_t fallback, uint64_t *error);

bool vive_wmall_packet(uint64_t job, const uint8_t *src, size_t src_size, uint8_t *history,
    size_t history_size, uint8_t *state, size_t state_size, uint64_t count, uint64_t align, uint64_t cap,
    uint64_t prefix, uint64_t width, uint64_t invalid, uint64_t *result, uint64_t *publish);
bool vive_wmall_flush(uint8_t *state, size_t state_size);

bool vive_wmall_stereo(uint8_t *planes, size_t planes_size, uint64_t count, uint64_t stride, uint64_t big);
bool vive_wmall_reconstruct_ac(uint8_t *samples, size_t samples_size, uint8_t *previous,
    size_t previous_size, const uint8_t *coeff, size_t coeff_size, uint64_t order, uint64_t shift,
    uint64_t count, uint64_t big);
bool vive_wmall_update_speed(uint8_t *updates, size_t updates_size, uint64_t order, uint64_t recent,
    uint64_t version, uint64_t high, uint64_t big);
bool vive_wmall_cdlms_stage(uint8_t *samples, size_t samples_size, uint8_t *coeff, size_t coeff_size,
    uint8_t *history, size_t history_size, uint8_t *updates, size_t updates_size, uint64_t order,
    uint64_t scale, uint64_t initial, uint64_t bits, uint64_t speed, uint64_t wide, uint64_t big,
    uint64_t *next);
bool vive_wmall_mclms(uint8_t *samples, size_t samples_size, uint8_t *coeff, size_t coeff_size,
    uint8_t *current, size_t current_size, uint8_t *history, size_t history_size, uint8_t *updates,
    size_t updates_size, uint8_t *pred, size_t pred_size, uint64_t stride, uint64_t count, uint64_t channels,
    uint64_t order, uint64_t scale, uint64_t initial, uint64_t bits, uint64_t coded, uint64_t big,
    uint64_t *next);
bool vive_wmall_pcm(const uint8_t *samples, size_t samples_size, uint8_t *out, size_t out_size,
    uint64_t count, uint64_t padding, uint64_t wide, uint64_t big);


bool vive_wmall_tiles(const uint8_t *src, size_t src_size, uint8_t *record, size_t record_size,
    uint8_t *progress, size_t progress_size, uint64_t start, uint64_t limit, uint64_t samples,
    uint64_t minimum, uint64_t max_tiles, uint64_t channels, uint64_t *next, uint64_t *accepted);
bool vive_wmall_ac_header(const uint8_t *src, size_t src_size, uint8_t *coeff, size_t coeff_size,
    uint64_t start, uint64_t limit, uint64_t big, uint64_t *next, uint64_t *order, uint64_t *scaling);
bool vive_wmall_mclms_header(const uint8_t *src, size_t src_size, uint8_t *coeff, size_t coeff_size,
    uint8_t *current, size_t current_size, uint64_t start, uint64_t limit, uint64_t channels, uint64_t big,
    uint64_t *next, uint64_t *order, uint64_t *scaling);
bool vive_wmall_cdlms_header(const uint8_t *src, size_t src_size, uint8_t *stages, size_t stages_size,
    uint8_t *totals, size_t totals_size, uint64_t start, uint64_t limit, uint64_t channels, uint64_t stride,
    uint64_t coeff_offset, uint64_t big, uint64_t *next, uint64_t *accepted);
bool vive_wmall_lpc_header(const uint8_t *src, size_t src_size, uint8_t *coeff, size_t coeff_size,
    uint64_t start, uint64_t limit, uint64_t channels, uint64_t big, uint64_t *next, uint64_t *order,
    uint64_t *scaling, uint64_t *integer);
bool vive_wmall_residues(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size, uint64_t start,
    uint64_t limit, uint64_t tile, uint64_t frame, uint64_t depth, uint64_t seek, uint64_t inter,
    uint64_t scaling, uint64_t counter, uint64_t position, uint64_t average, uint64_t big, uint64_t *next,
    uint64_t *accepted, uint64_t *transient, uint64_t *pos, uint64_t *time, uint64_t *sum);
bool vive_wmall_raw_plane(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size, uint64_t start,
    uint64_t limit, uint64_t count, uint64_t width, uint64_t big, uint64_t *next);

bool vive_wmall_tile_group(uint8_t *channels, size_t channels_size, uint64_t count, uint64_t samples,
    uint64_t *length, uint64_t *membership, uint64_t *complete);
bool vive_wmall_decode_tile(uint64_t job, const uint8_t *src, size_t src_size, uint8_t *modes,
    size_t modes_size, uint8_t *config, size_t config_size, uint8_t *coded, size_t coded_size,
    uint64_t start, uint64_t limit, uint64_t count, uint64_t channels, uint64_t membership, uint64_t depth,
    uint64_t version, uint64_t big, uint64_t *next, uint64_t *status);
bool vive_wmall_dequantize(uint8_t *planes, size_t planes_size, uint64_t channels, uint64_t stride,
    uint64_t count, uint64_t quant, uint64_t big);

bool vive_wma_frame_len_bits(uint64_t rate, uint64_t version, uint64_t flags, uint64_t *bits);
bool wmf_prepare(uint64_t raw, uint64_t size, uint64_t *status);
bool wmf_tiles(uint64_t raw, uint64_t at, uint64_t *next, uint64_t *status);
bool wmf_subframe(uint64_t raw, uint64_t at, uint64_t *next, uint64_t *status);
bool wmf_gain(uint64_t raw, uint64_t val);
bool wmf_size(uint64_t raw, uint64_t val);
bool wmf_drop(uint64_t raw);
bool wmf_lost(uint64_t raw);
bool wmf_begin(uint64_t raw);
bool wmf_tile_state(uint64_t raw, uint64_t *done, uint64_t *decoded);
bool wmf_prefix(uint64_t raw, uint64_t valid);
bool wmf_full(uint64_t raw);
bool wmf_commit(uint64_t raw);
bool wmh_clear_fixed(uint64_t raw);
bool wmh_clear_stage(uint64_t raw, uint64_t ch, uint64_t level);
bool wmh_reset_stage(uint64_t raw, uint64_t ch, uint64_t level);
bool wmh_reset_transient(uint64_t raw, uint64_t ch, uint64_t count);
bool wmh_clear_average(uint64_t raw, uint64_t ch);
bool wmp_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool wmp_splicing(uint64_t);
bool wmp_missing(uint64_t, uint64_t, uint64_t);
bool wmp_overread(uint64_t, uint64_t);
bool wmp_short_buffer(uint64_t);
bool wmt_clear(uint64_t raw);
bool wmt_reset(uint64_t raw);
bool wmt_seek(uint64_t raw, uint64_t seek);
bool wmt_ac(uint64_t raw, uint64_t at, uint64_t *next);
bool wmt_multi(uint64_t raw, uint64_t at, uint64_t *next);
bool wmt_cascade_header(uint64_t raw, uint64_t at, uint64_t *next, uint64_t *accepted);
bool wmt_lpc(uint64_t raw, uint64_t at, uint64_t *next);
bool wmt_ready(uint64_t raw, uint64_t *order);
bool wmt_wait(uint64_t raw);
bool wmt_raw(uint64_t raw, uint64_t ch, uint64_t at, uint64_t count, uint64_t bits, uint64_t *next);
bool wmt_residue(uint64_t raw, uint64_t ch, uint64_t at, uint64_t count, uint64_t *next);
bool wmt_adapt(uint64_t raw, uint64_t ch, uint64_t high);
bool wmt_cascade(uint64_t raw, uint64_t ch, uint64_t count, uint64_t wide);
bool wmt_zero(uint64_t raw, uint64_t ch, uint64_t count);
bool wmt_apply_multi(uint64_t raw, uint64_t count);
bool wmt_apply_stereo(uint64_t raw, uint64_t count);
bool wmt_apply_ac(uint64_t raw, uint64_t count);
bool wmt_scale(uint64_t raw, uint64_t count, uint64_t quant);
bool wmt_write(uint64_t raw, uint64_t ch, uint64_t count, uint64_t pad, uint64_t wide);
#endif
