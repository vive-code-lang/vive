/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_ENTRY_H
#define VIVE_HEVC_ENTRY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_entry_header(const uint8_t *src, size_t size, uint64_t job, uint64_t cursor,
                            uint64_t end, uint64_t cap, uint64_t enabled,
                            uint64_t *next, uint64_t *status);
bool vive_hevc_entry_offsets(const uint8_t *widths, size_t width_bytes,
                             const uint8_t *skipped, size_t skipped_bytes,
                             uint8_t *offsets, size_t offset_bytes, uint8_t *sizes, size_t size_bytes,
                             uint64_t start, uint64_t length, uint64_t big);
bool vive_hevc_run_slice_segments(uint64_t job, uint64_t *status);
bool vive_hevc_decode_row(uint64_t job, uint64_t row, uint64_t wave, uint64_t *status);

/* Typed services called by the Surface workers. */
bool ff_vive_hentries_count(uint64_t, uint64_t);
bool ff_vive_hentries_error(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hentries_reserve(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hentries_store(uint64_t, uint64_t, uint64_t);
bool ff_vive_hentry_clear_offsets(uint64_t);
bool ff_vive_hentry_error(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hentry_first_group(uint64_t, uint64_t);
bool ff_vive_hentry_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hentry_hardware(uint64_t, uint64_t *);
bool ff_vive_hentry_increment(uint64_t);
bool ff_vive_hentry_initialized(uint64_t);
bool ff_vive_hentry_list_error(uint64_t);
bool ff_vive_hentry_lists(uint64_t, uint64_t *);
bool ff_vive_hentry_mode(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hentry_previous(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hentry_quantization(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hentry_serial(uint64_t, uint64_t *);
bool ff_vive_hentry_set_qp(uint64_t, uint64_t);
bool ff_vive_hrow_await(uint64_t, uint64_t, uint64_t);
bool ff_vive_hrow_cabac(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrow_column(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrow_dimensions(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hrow_end_x(uint64_t, uint64_t);
bool ff_vive_hrow_error(uint64_t, uint64_t *);
bool ff_vive_hrow_filter_options(uint64_t, uint64_t);
bool ff_vive_hrow_filters(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hrow_final(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hrow_init_worker(uint64_t);
bool ff_vive_hrow_label(uint64_t, uint64_t, uint64_t);
bool ff_vive_hrow_neighbours(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hrow_qp(uint64_t);
bool ff_vive_hrow_report(uint64_t, uint64_t, uint64_t);
bool ff_vive_hrow_rs(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrow_sao(uint64_t, uint64_t, uint64_t);
bool ff_vive_hrow_save(uint64_t, uint64_t);
bool ff_vive_hrow_slice(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hrow_slice_at(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrow_stop(uint64_t);
bool ff_vive_hrow_tile(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrow_tree(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrow_ts(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hwpp_clear_error(uint64_t);
bool ff_vive_hwpp_error(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hwpp_execute_rows(uint64_t, uint64_t);
bool ff_vive_hwpp_grow_locals(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hwpp_grow_progress(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hwpp_init_local(uint64_t, uint64_t);
bool ff_vive_hwpp_init_progress(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hwpp_local_count(uint64_t, uint64_t);
bool ff_vive_hwpp_offsets(uint64_t, uint64_t *);
bool ff_vive_hwpp_progress_count(uint64_t, uint64_t *);
bool ff_vive_hwpp_release_results(uint64_t);
bool ff_vive_hwpp_reset_progress(uint64_t, uint64_t);
bool ff_vive_hwpp_reset_worker(uint64_t, uint64_t);
bool ff_vive_hwpp_results(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hwpp_row_result(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hwpp_set_data(uint64_t);
bool ff_vive_hwpp_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hwpp_store_progress_count(uint64_t, uint64_t);
#endif
