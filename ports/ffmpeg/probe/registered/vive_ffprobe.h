/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_REGISTERED_FFPROBE_H
#define VIVE_REGISTERED_FFPROBE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffprobe_dump_format(const uint8_t *p0, size_t n0, uint64_t *result);
bool vive_ffprobe_entries(uint64_t x0, uint64_t x1, const uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint8_t *p5, size_t n5, uint64_t *result0, uint64_t *result1);
bool vive_ffprobe_formatter(uint8_t *p0, size_t n0, uint64_t *result0, uint64_t *result1);
bool vive_ffprobe_mark_section(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3);
bool vive_ffprobe_media_section(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_ffprobe_packets(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result0, uint64_t *result1);
bool vive_ffprobe_read_plan(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_ffprobe_report(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t *result);
bool vive_ffprobe_resolve_sections(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1);
bool vive_probe_escape_bytes(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result0, uint64_t *result1);
bool vive_probe_quote(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);

bool ff_vive_probe_add_name(uint64_t, uint8_t *, size_t, uint8_t *, size_t);
bool ff_vive_probe_analyze_side(uint64_t, uint64_t);
bool ff_vive_probe_attach(uint64_t, uint64_t *);
bool ff_vive_probe_chapters(uint64_t, uint64_t *);
bool ff_vive_probe_child(uint64_t, uint64_t, uint64_t *);
bool ff_vive_probe_clear_log(uint64_t);
bool ff_vive_probe_count_frame(uint64_t);
bool ff_vive_probe_count_packet(uint64_t);
bool ff_vive_probe_decoder(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_probe_dictionary(uint64_t, uint64_t *);
bool ff_vive_probe_direct_selection(uint64_t, uint64_t *);
bool ff_vive_probe_drain_stream(uint64_t, uint64_t);
bool ff_vive_probe_emit_frame(uint64_t);
bool ff_vive_probe_emit_packet(uint64_t, uint64_t);
bool ff_vive_probe_emit_subtitle(uint64_t);
bool ff_vive_probe_equal_name(uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_probe_finish_media(uint64_t);
bool ff_vive_probe_flush_decoder(uint64_t);
bool ff_vive_probe_format(uint64_t, uint64_t *);
bool ff_vive_probe_frame_sides(uint64_t, uint64_t *);
bool ff_vive_probe_free_subtitle(uint64_t);
bool ff_vive_probe_groups(uint64_t, uint64_t *);
bool ff_vive_probe_grow(uint64_t, uint64_t, uint64_t *);
bool ff_vive_probe_intervals(uint64_t, uint64_t *);
bool ff_vive_probe_match(uint64_t, uint64_t, uint64_t *);
bool ff_vive_probe_match_log(uint64_t, uint8_t *, size_t);
bool ff_vive_probe_packet_info(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_probe_packet_unref(uint64_t);
bool ff_vive_probe_programs(uint64_t, uint64_t *);
bool ff_vive_probe_pull(uint64_t, uint64_t *);
bool ff_vive_probe_receive(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_probe_release_names(uint64_t);
bool ff_vive_probe_select(uint64_t, uint64_t, uint64_t);
bool ff_vive_probe_send(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_probe_set_selection(uint64_t, uint64_t, uint64_t);
bool ff_vive_probe_start_media(uint64_t, uint64_t);
bool ff_vive_probe_stream_count(uint64_t, uint64_t *);
bool ff_vive_probe_stream_sizes(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_probe_streams(uint64_t, uint64_t *);
bool ff_vive_probe_subtitle(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_probe_time(uint64_t, uint64_t, uint64_t *);

#endif
