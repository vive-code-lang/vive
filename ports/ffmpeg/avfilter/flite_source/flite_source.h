/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FLITE_SOURCE_H
#define VIVE_FLITE_SOURCE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_flite_activate(uint64_t ctx, uint64_t pts, uint64_t limit, uint64_t rate,
                         uint64_t wanted, uint64_t idle, uint64_t oom, uint64_t *code);
bool vive_flite_chunk(uint64_t ctx, uint64_t samples, uint64_t count, uint64_t channels,
                      uint64_t rate, uint64_t *keep);
bool vive_flite_config(uint64_t link, uint64_t rate);
bool vive_flite_file_text(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size);
bool vive_flite_formats(uint64_t ctx, uint64_t channels, uint64_t rate, uint64_t *code);
bool vive_flite_init(uint64_t ctx, uint64_t list, uint64_t count, uint64_t file, uint64_t text,
                     uint64_t invalid, uint64_t exitcode, uint64_t external, uint64_t unknown,
                     uint64_t oom, uint64_t bug, uint64_t *code);
bool vive_flite_uninit(uint64_t ctx, uint64_t selected);

bool vfl_alloc_frame(uint64_t, uint64_t, uint64_t *);
bool vfl_attach_stream(uint64_t);
bool vfl_attach_voice(uint64_t, uint64_t, uint64_t);
bool vfl_available(uint64_t, uint64_t *);
bool vfl_clock(uint64_t, uint64_t, uint64_t, uint64_t);
bool vfl_copy(uint64_t, uint64_t, uint64_t);
bool vfl_destroy_fifo(uint64_t);
bool vfl_entry(uint64_t, uint64_t *, uint64_t *);
bool vfl_finish(uint64_t, uint64_t);
bool vfl_forward(uint64_t, uint64_t, uint64_t *);
bool vfl_has_fifo(uint64_t, uint64_t *);
bool vfl_initialized(uint64_t *);
bool vfl_layout(uint64_t, uint64_t, uint64_t *);
bool vfl_lock(uint64_t *);
bool vfl_log(uint64_t, uint64_t, uint64_t);
bool vfl_map(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vfl_matches(uint64_t, uint64_t, uint64_t *);
bool vfl_new_fifo(uint64_t, uint64_t);
bool vfl_new_stream(uint64_t);
bool vfl_print_voice(uint64_t, uint64_t, uint64_t);
bool vfl_rate(uint64_t, uint64_t, uint64_t *);
bool vfl_read(uint64_t, uint64_t, uint64_t);
bool vfl_ready(uint64_t, uint64_t);
bool vfl_register(uint64_t, uint64_t *);
bool vfl_reserve(uint64_t, uint64_t);
bool vfl_s16(uint64_t, uint64_t *);
bool vfl_set_entry(uint64_t, uint64_t, uint64_t);
bool vfl_speak(uint64_t, uint64_t);
bool vfl_stamp(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vfl_start(uint64_t *);
bool vfl_started(void);
bool vfl_tokenize(uint64_t, uint64_t, uint64_t *);
bool vfl_unlock(uint64_t);
bool vfl_unmap(uint64_t, uint64_t);
bool vfl_unregister(uint64_t, uint64_t);
bool vfl_wave_properties(uint64_t, uint64_t, uint64_t);
bool vfl_write(uint64_t, uint64_t, uint64_t);
#endif
