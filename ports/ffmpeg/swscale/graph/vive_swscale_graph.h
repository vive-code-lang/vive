/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_GRAPH_H
#define VIVE_SWSCALE_GRAPH_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "graph_vector_execute.h"
#include "graph_diagnostics.h"
bool vive_sws_graph_transfer(const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_clear(uint8_t *, size_t, const uint8_t *, size_t);
bool vive_sws_graph_plan(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_graph_uint_lane(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_fraction(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_sws_graph_uint_cast(const uint8_t *, size_t, uint8_t *, size_t,
                              uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_field(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_float_lane(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_float_cast(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_dither(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_affine(const uint8_t *, size_t, const uint8_t *, size_t,
                          const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_dither_table(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_linear_table(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool ff_vive_sws_graph_op(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_order(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_constant(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_type(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_table(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_entry(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sws_graph_match(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_constants(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_shuffle(uint64_t, uint64_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_graph_identity(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_widest(uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_matrix_mask(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_sws_graph_apply(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_forward(uint64_t, uint64_t);
bool ff_vive_sws_graph_backward(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_forward(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_backward(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_analyze(uint64_t, uint64_t);
bool vive_sws_graph_optimize(uint64_t, uint64_t *);
bool ff_vive_sws_graph_facts(uint64_t, uint64_t *);
bool ff_vive_sws_graph_next_unused(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_drop(uint64_t, uint64_t);
bool ff_vive_sws_graph_visit(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_scalar_rule(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_graph_read_rule(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_graph_swizzle_rule(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_graph_clear_rule(const uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_clamp_rule(const uint8_t *, size_t, const uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_dither_rule(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sws_graph_linear_rule(const uint8_t *, size_t, const uint8_t *, size_t,
                                uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_graph_move_clear(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sws_graph_move_swizzle(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sws_graph_move_scale(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_setup_plane(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_bind_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_stride(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_bump(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_geometry(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_rect(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_tail_kernel(uint64_t);
bool vive_sws_graph_rwshape(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_graph_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_dispatch(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_chroma_anchor(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_select_pass(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_setup_pass(uint64_t);
bool ff_vive_sws_graph_run_pass(uint64_t, uint64_t);
bool ff_vive_sws_graph_workers(uint64_t, uint64_t);
bool ff_vive_sws_graph_field_pitch(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_field_plane(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_slice(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sws_graph_chroma(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_graph_frame_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_render(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_io_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_stage_input(uint64_t, uint64_t *);
bool ff_vive_sws_graph_stage_output(uint64_t, uint64_t *);
bool ff_vive_sws_graph_copy_visible(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_create_ops(uint64_t, uint64_t *);
bool ff_vive_sws_graph_read_format(uint64_t, uint64_t *);
bool ff_vive_sws_graph_read_color(uint64_t, uint64_t *);
bool ff_vive_sws_graph_write_color(uint64_t, uint64_t *);
bool ff_vive_sws_graph_write_format(uint64_t, uint64_t *);
bool ff_vive_sws_graph_optimize_ops(uint64_t, uint64_t *);
bool ff_vive_sws_graph_compile_ops(uint64_t, uint64_t *);
bool ff_vive_sws_graph_convert_legacy(uint64_t, uint64_t *);
bool ff_vive_sws_graph_new_lut(uint64_t, uint64_t *);
bool ff_vive_sws_graph_lut_formats(uint64_t, uint64_t *);
bool ff_vive_sws_graph_input_format(uint64_t, uint64_t *);
bool ff_vive_sws_graph_generate_lut(uint64_t, uint64_t *);
bool ff_vive_sws_graph_append_lut(uint64_t, uint64_t *);
bool ff_vive_sws_graph_finish_format(uint64_t, uint64_t *);
bool ff_vive_sws_graph_output_format(uint64_t, uint64_t *);
bool ff_vive_sws_graph_have_pass(uint64_t, uint64_t *);
bool ff_vive_sws_graph_append_copy(uint64_t, uint64_t *);
bool ff_vive_sws_graph_free_ops(uint64_t);
bool ff_vive_sws_graph_free_lut(uint64_t);
bool ff_vive_sws_graph_color_info(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_infer_map(uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_convert(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_initialize(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_allocate(uint64_t, uint64_t *);
bool ff_vive_sws_graph_start_threads(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_assign_threads(uint64_t, uint64_t);
bool ff_vive_sws_graph_init_passes(uint64_t, uint64_t *);
bool ff_vive_sws_graph_discard(uint64_t);
bool ff_vive_sws_graph_stop_threads(uint64_t);
bool ff_vive_sws_graph_release_pass(uint64_t, uint64_t);
bool ff_vive_sws_graph_release_graph(uint64_t);
bool ff_vive_sws_graph_same_formats(uint64_t, uint64_t *);
bool ff_vive_sws_graph_same_options(uint64_t, uint64_t *);
bool ff_vive_sws_graph_metadata(uint64_t);
bool ff_vive_sws_graph_clear_cache(uint64_t);
bool ff_vive_sws_graph_create_cached(uint64_t, uint64_t *);
bool ff_vive_sws_graph_check_size(uint64_t, uint64_t *);
bool ff_vive_sws_graph_image_strides(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_image_pitch(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_set_image_pitch(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_plane_sizes(uint64_t, uint64_t *);
bool ff_vive_sws_graph_plane_size(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_allocate_plane(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_new_frame(uint64_t, uint64_t *);
bool ff_vive_sws_graph_fill_frame(uint64_t, uint64_t *);
bool ff_vive_sws_graph_free_frame(uint64_t);
bool ff_vive_sws_graph_bind_frame(uint64_t);
bool ff_vive_sws_graph_create_pass(uint64_t, uint64_t *);
bool ff_vive_sws_graph_create_buffer(uint64_t, uint64_t *);
bool ff_vive_sws_graph_fill_input(uint64_t, uint64_t *);
bool ff_vive_sws_graph_shape_pass(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_store_pass(uint64_t, uint64_t *);
bool ff_vive_sws_graph_drop_pass(uint64_t);
bool vive_sws_graph_create(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sws_graph_release(uint64_t, uint64_t);
bool vive_sws_graph_cached(uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_planes(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_output(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_add(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_take_cascade(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_free_parent(uint64_t);
bool ff_vive_sws_graph_prepare_alpha(uint64_t, uint64_t *);
bool ff_vive_sws_graph_decode_xyz(uint64_t, uint64_t *);
bool ff_vive_sws_graph_set_resampler(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_allocate_slices(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_new_slice(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_clone_options(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_initialize_slice(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_bind_colorspace(uint64_t, uint64_t);
bool ff_vive_sws_graph_encode_xyz(uint64_t, uint64_t *);
bool ff_vive_sws_graph_new_resampler(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_mark_incomplete(uint64_t);
bool ff_vive_sws_graph_chroma_options(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_assign_chroma(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_warn_chroma(uint64_t);
bool ff_vive_sws_graph_initialize_resampler(uint64_t, uint64_t *);
bool ff_vive_sws_graph_close_resampler(uint64_t);
bool ff_vive_sws_graph_set_colorspace(uint64_t);
bool ff_vive_sws_graph_own_resampler(uint64_t, uint64_t *);
bool vive_sws_graph_legacy_subpass(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_legacy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_clone_list(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_retain_matrix(uint64_t, uint64_t);
bool ff_vive_sws_graph_release_item(uint64_t, uint64_t);
bool ff_vive_sws_graph_move_items(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_set_count(uint64_t, uint64_t);
bool ff_vive_sws_graph_grow_items(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_place_item(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_discard_item(uint64_t);
bool ff_vive_sws_graph_free_storage(uint64_t);
bool vive_sws_graph_duplicate(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_remove(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_insert(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_free_list(uint64_t, uint64_t);
bool ff_vive_sws_graph_new_copy(uint64_t, uint64_t *);
bool ff_vive_sws_graph_analyze_copy(uint64_t);
bool ff_vive_sws_graph_choose_kernel(uint64_t, uint64_t *);
bool ff_vive_sws_graph_use_kernel(uint64_t);
bool ff_vive_sws_graph_failed_kernel(uint64_t, uint64_t);
bool ff_vive_sws_graph_close_copy(uint64_t);
bool ff_vive_sws_graph_backend_format(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_try_backend(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_selected_backend(uint64_t, uint64_t);
bool ff_vive_sws_graph_missing_backend(uint64_t);
bool ff_vive_sws_graph_new_chain(uint64_t, uint64_t *);
bool ff_vive_sws_graph_chain_step(uint64_t, uint64_t *);
bool ff_vive_sws_graph_abort_chain(uint64_t);
bool ff_vive_sws_graph_finish_chain(uint64_t);
bool vive_sws_graph_backend(uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_backends(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_portable(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_setup_entry(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_append_entry(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_drop_entry(uint64_t, uint64_t);
bool ff_vive_sws_graph_advance_op(uint64_t, uint64_t *);
bool ff_vive_sws_graph_store_kernel(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_drop_kernel(uint64_t, uint64_t);
bool ff_vive_sws_graph_free_chain(uint64_t);
bool vive_sws_graph_compile_tables(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_append(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_free_chain(uint64_t, uint64_t);
bool ff_vive_sws_graph_alias_input(uint64_t, uint64_t *);
bool ff_vive_sws_graph_missing_io(uint64_t);
bool ff_vive_sws_graph_rewrite_pass(uint64_t, uint64_t *);
bool ff_vive_sws_graph_analyze_pass(uint64_t);
bool ff_vive_sws_graph_alloc_op_pass(uint64_t, uint64_t *);
bool ff_vive_sws_graph_compile_op_pass(uint64_t, uint64_t *);
bool ff_vive_sws_graph_bind_sides(uint64_t);
bool ff_vive_sws_graph_attach_op_pass(uint64_t, uint64_t *);
bool ff_vive_sws_graph_close_op_pass(uint64_t);
bool vive_sws_graph_compile_pass(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_plane_slice(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sws_graph_shuffle_pixels(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_reverse_lanes(uint8_t *, size_t, uint64_t);
bool vive_sws_graph_vector_clear(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_sws_graph_repeat_clear(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_sws_graph_f32_table(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_sws_graph_vector_dither(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_sws_graph_shuffle_geometry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_graph_vector_plan(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_fast_shuffle(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_vector_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_begin_vector(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_vector_op(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_bind_vector(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_end_vector(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_discard_vector(uint64_t, uint64_t);
bool vive_sws_graph_fill_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_fringe(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_stage_plane(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_copy_plane(uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_tail_block(uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_copy_span(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_begin_row(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_enter_block(uint64_t, uint64_t);
bool vive_sws_graph_blocks(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_plane_copy(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_plane_fill(uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_plane_program(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_graph_equal_options(const uint8_t *, size_t, const uint8_t *, size_t,
                                  const uint8_t *, size_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_reference(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_unref(uint64_t, uint64_t);
bool ff_vive_sws_graph_publish_refs(uint64_t);
bool ff_vive_sws_graph_begin_legacy(uint64_t, uint64_t *);
bool ff_vive_sws_graph_send_legacy(uint64_t, uint64_t *);
bool ff_vive_sws_graph_receive_legacy(uint64_t, uint64_t *);
bool ff_vive_sws_graph_end_legacy(uint64_t);
bool ff_vive_sws_graph_setup_frame(uint64_t, uint64_t *);
bool ff_vive_sws_graph_storage(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_noop(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_share_frame(uint64_t, uint64_t *);
bool ff_vive_sws_graph_allocate_output(uint64_t, uint64_t *);
bool ff_vive_sws_graph_render_field(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sws_graph_share(uint64_t, uint64_t, uint64_t *);
bool vive_sws_graph_scale_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_graph_option(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_invalid_option(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_frame_domain(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_device_domain(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_setup_device(uint64_t, uint64_t *);
bool ff_vive_sws_graph_field_formats(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_admit_formats(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_initialize_field(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_graph_reject_field(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_graph_clear_field(uint64_t, uint64_t);
bool vive_sws_graph_prepare_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
