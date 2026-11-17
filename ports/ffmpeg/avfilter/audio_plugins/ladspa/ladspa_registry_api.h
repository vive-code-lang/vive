/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LADSPA_REGISTRY_API_H
#define VIVE_LADSPA_REGISTRY_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ladspa_command(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ladspa_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ladspa_latency(uint64_t, uint64_t, uint64_t *);
bool vive_ladspa_options(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ladspa_print(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ladspa_search(uint64_t, const uint8_t *, size_t, uint64_t *);
bool vive_ladspa_uninit(uint64_t);

bool vlr_allocate_fifo(uint64_t);
bool vlr_allocate_port_field(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vlr_append_input(uint64_t, uint64_t *);
bool vlr_apply_options(uint64_t, uint64_t *);
bool vlr_cleanup_handle(uint64_t, uint64_t);
bool vlr_close_library(uint64_t);
bool vlr_command_port(const uint8_t *, size_t, uint64_t *);
bool vlr_control_port(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vlr_deactivate_handle(uint64_t, uint64_t);
bool vlr_descriptor_at(uint64_t, uint64_t, uint64_t *);
bool vlr_descriptor_symbol(uint64_t, uint64_t *);
bool vlr_direct_library(uint64_t, uint64_t *);
bool vlr_free_field(uint64_t, uint64_t);
bool vlr_free_fifo(uint64_t);
bool vlr_help_header(uint64_t, uint64_t);
bool vlr_hint(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vlr_init_value(uint64_t, uint64_t, uint64_t, uint64_t);
bool vlr_invalid_syntax(uint64_t);
bool vlr_latency_name(uint64_t, uint64_t, uint64_t *);
bool vlr_list_entry(uint64_t, uint64_t, uint64_t, uint64_t);
bool vlr_list_header(uint64_t);
bool vlr_log_control(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vlr_map_port(uint64_t, uint64_t, uint64_t, uint64_t);
bool vlr_mark_set(uint64_t, uint64_t);
bool vlr_match_plugin(uint64_t, uint64_t, uint64_t *);
bool vlr_named_value(const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vlr_parse_value(const uint8_t *, size_t, uint64_t *);
bool vlr_port_count(uint64_t, uint64_t *);
bool vlr_port_error(uint64_t, uint64_t, uint64_t, uint64_t);
bool vlr_port_type(uint64_t, uint64_t, uint64_t *);
bool vlr_registry_error(uint64_t, uint64_t, uint64_t);
bool vlr_release_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vlr_report_ports(uint64_t);
bool vlr_required_value(uint64_t, uint64_t, uint64_t *);
bool vlr_round_latency(uint64_t, uint64_t *);
bool vlr_search_environment(uint64_t, uint64_t *);
bool vlr_select_descriptor(uint64_t, uint64_t);
bool vlr_set_counts(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vlr_standard_directory(uint64_t, uint64_t, uint64_t *);
bool vlr_start_clock(uint64_t);
bool vlr_try_directory(uint64_t, const uint8_t *, size_t, uint64_t *);
bool vlr_write_control(uint64_t, uint64_t, uint64_t);
#endif
