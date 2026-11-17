/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_GRAPH_DRIVER_H
#define VIVE_FFMPEG_GRAPH_DRIVER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vgd_filter_count(uint64_t, uint64_t *);
bool vgd_filter_at(uint64_t, uint64_t, uint64_t *);
bool vgd_pad_count(uint64_t, uint64_t, uint64_t *);
bool vgd_link_at(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vgd_media_type(uint64_t, uint64_t *);
bool vgd_slot_mask(uint64_t, uint64_t, uint64_t *);
bool vgd_check_slot(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vgd_query_one(uint64_t, uint64_t *);
bool vgd_config_array(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vgd_config_element(uint64_t, uint64_t, uint64_t, uint64_t);
bool vgd_query_two(uint64_t, uint64_t, uint64_t *);
bool vgd_free_arrays(uint64_t);
bool vgd_query_error(uint64_t, uint64_t);
bool vgd_defaults(uint64_t, uint64_t *);
bool vive_gd_query_filter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vgd_endpoint(uint64_t, uint64_t, uint64_t *);
bool vgd_missing(uint64_t, uint64_t, uint64_t, uint64_t);
bool vgd_configure_sink(uint64_t, uint64_t *);
bool vgd_check_image(uint64_t, uint64_t, uint64_t *);
bool vgd_age(uint64_t, uint64_t);
bool vgd_sink_array(uint64_t, uint64_t *);
bool vgd_sink_entry(uint64_t, uint64_t, uint64_t);
bool vgd_publish_sinks(uint64_t, uint64_t, uint64_t);
bool vgd_buffer_limit(uint64_t, uint64_t *);
bool vgd_set_limit(uint64_t, uint64_t);
bool vgd_query_round(uint64_t, uint64_t, uint64_t *);
bool vgd_unfinished(uint64_t);
bool vgd_reduce(uint64_t, uint64_t *);
bool vgd_swap_formats(uint64_t);
bool vgd_swap_rates(uint64_t);
bool vgd_swap_layouts(uint64_t);
bool vgd_pick(uint64_t, uint64_t *);
bool vive_gd_configure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vgd_query(uint64_t, uint64_t *);
bool vgd_debug_filter(uint64_t, uint64_t);
bool vgd_merger_count(uint64_t, uint64_t *);
bool vgd_merger_at(uint64_t, uint64_t, uint64_t *);
bool vgd_lists(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vgd_preview(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vgd_merge_lists(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vgd_same_converter(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vgd_record_converter(uint64_t, uint64_t, uint64_t);
bool vgd_record_merger(uint64_t, uint64_t, uint64_t);
bool vgd_auto_disabled(uint64_t, uint64_t *);
bool vgd_conversion_filter(uint64_t, uint64_t, uint64_t *);
bool vgd_rejected(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vgd_create_converter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vgd_insert_converter(uint64_t, uint64_t, uint64_t *);
bool vgd_converter_at(uint64_t, uint64_t, uint64_t *);
bool vgd_validate_refs(uint64_t);
bool vgd_impossible(uint64_t, uint64_t, uint64_t, uint64_t);
bool vgd_summary(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vgd_stuck_begin(uint64_t);
bool vgd_stuck_name(uint64_t, uint64_t);
bool vgd_stuck_end(uint64_t);
bool vive_gd_query_round(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
