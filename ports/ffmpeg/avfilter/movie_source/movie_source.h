/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MOVIE_SOURCE_H
#define VIVE_MOVIE_SOURCE_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include "movie_buffers_api.h"

bool vive_movie_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *);
bool vive_movie_default_spec(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
                             uint64_t *);
bool vive_movie_command(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *,
                        size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *);
bool vive_movie_output_count(const uint8_t *, size_t, uint64_t *);
bool vive_movie_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_movie_uninit(uint64_t, uint64_t);

bool vm_discontinuity(uint64_t, uint64_t, uint64_t, uint64_t);
bool vm_drained(uint64_t, uint64_t, uint64_t *);
bool vm_emit(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vm_empty_hex_width(uint64_t *);
bool vm_end_stream(uint64_t, uint64_t);
bool vm_file_eof(uint64_t, uint64_t);
bool vm_flush(uint64_t, uint64_t);
bool vm_has_packet(uint64_t, uint64_t *);
bool vm_log_rewind(uint64_t, uint64_t);
bool vm_loop_count(uint64_t, uint64_t);
bool vm_loop_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vm_mark_drained(uint64_t, uint64_t, uint64_t);
bool vm_packet_index(uint64_t, uint64_t *, uint64_t *);
bool vm_packet_output(uint64_t, uint64_t, uint64_t *);
bool vm_read(uint64_t, uint64_t *);
bool vm_ready(uint64_t);
bool vm_receive(uint64_t, uint64_t, uint64_t *);
bool vm_remember_pts(uint64_t, uint64_t, uint64_t);
bool vm_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vm_submit(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vm_timing(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vm_unref(uint64_t);
bool vm_wanted(uint64_t, uint64_t, uint64_t *);
bool vmi_append(uint64_t, uint64_t, uint64_t *);
bool vmi_best(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vmi_bind(uint64_t, uint64_t, uint64_t, uint64_t);
bool vmi_close(uint64_t);
bool vmi_decoder(uint64_t, uint64_t, uint64_t *);
bool vmi_direct_spec(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vmi_discard(uint64_t, uint64_t);
bool vmi_file_state(uint64_t, uint64_t *, uint64_t *);
bool vmi_guess(uint64_t, uint64_t, uint64_t *);
bool vmi_initial_seek(uint64_t, uint64_t, uint64_t *);
bool vmi_map(uint64_t, uint64_t, uint64_t);
bool vmi_match(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vmi_new_decoder(uint64_t, uint64_t, uint64_t);
bool vmi_new_frame(uint64_t, uint64_t);
bool vmi_new_map(uint64_t, uint64_t);
bool vmi_new_packet(uint64_t);
bool vmi_new_streams(uint64_t, uint64_t);
bool vmi_next_spec(uint64_t, uint64_t *);
bool vmi_note(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vmi_open(uint64_t, uint64_t *);
bool vmi_parameters(uint64_t, uint64_t, uint64_t *);
bool vmi_probe(uint64_t, uint64_t *);
bool vmi_release_decoder(uint64_t, uint64_t);
bool vmi_release_frame(uint64_t, uint64_t);
bool vmi_release_maps(uint64_t);
bool vmi_release_packet(uint64_t);
bool vmi_save_seek(uint64_t, uint64_t);
bool vmi_selected(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vmi_start(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vmi_threads(uint64_t, uint64_t *);
bool vmi_time_base(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vmi_type(uint64_t, uint64_t, uint64_t *);
#endif
