/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SPEECHNORM_H
#define VIVE_FFMPEG_SPEECHNORM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_speech_initialize(uint8_t *states, size_t states_size, uint64_t expansion);
bool vive_speech_activate(uint64_t ctx, uint8_t *global, size_t global_size, uint8_t *states,
                          size_t states_size, uint8_t *periods, size_t periods_size,
                          const uint8_t *selection, size_t selection_size, uint64_t rate, uint64_t num,
                          uint64_t den, uint64_t eof, uint64_t oom, uint64_t waiting, uint64_t *code);
bool vive_speech_config(uint64_t ctx, uint8_t *global, size_t global_size, uint64_t rate, uint64_t channels,
                        uint64_t expansion, uint64_t oom, uint64_t *code);
bool vive_speech_uninit(uint64_t ctx);
bool vive_speech_command(uint64_t job, uint8_t *global, size_t global_size, uint64_t before, uint64_t *code);
bool vive_speech_render(uint64_t job, uint8_t *global, size_t global_size, uint8_t *states,
                        size_t states_size, uint8_t *periods, size_t periods_size, const uint8_t *options,
                        size_t options_size, uint64_t count, uint64_t width, uint64_t link,
                        uint64_t disabled);
bool vive_speech_scale(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size, uint64_t prev,
                       uint64_t gain, uint64_t width, uint64_t linked, uint64_t big);
bool vive_speech_analyze(const uint8_t *src, size_t src_size, uint8_t *state, size_t state_size,
                         uint8_t *periods, size_t periods_size, uint64_t max_period, uint64_t width,
                         uint64_t big);

bool vsp_acknowledge(uint64_t, uint64_t *, uint64_t *);
bool vsp_allocate(uint64_t, uint64_t, uint64_t *);
bool vsp_analyze(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsp_backwards(uint64_t, uint64_t *);
bool vsp_command(uint64_t, uint64_t *, uint64_t *);
bool vsp_consume(uint64_t, uint64_t *, uint64_t *);
bool vsp_discard_queue(uint64_t);
bool vsp_excluded(uint64_t, uint64_t, uint64_t *);
bool vsp_finish(uint64_t, uint64_t, uint64_t);
bool vsp_free_layout(uint64_t);
bool vsp_free_storage(uint64_t);
bool vsp_get(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vsp_initialize(uint64_t, uint64_t);
bool vsp_layout_copy(uint64_t, uint64_t *);
bool vsp_layout_parse(uint64_t);
bool vsp_output(uint64_t, uint64_t, uint64_t);
bool vsp_peek(uint64_t, uint64_t *, uint64_t *);
bool vsp_properties(uint64_t, uint64_t);
bool vsp_queue(uint64_t, uint64_t);
bool vsp_queued(uint64_t, uint64_t, uint64_t *);
bool vsp_ready(uint64_t, uint64_t);
bool vsp_release(uint64_t);
bool vsp_request(uint64_t);
bool vsp_send(uint64_t, uint64_t, uint64_t *);
bool vsp_stop(uint64_t, uint64_t);
bool vsp_storage(uint64_t, uint64_t, uint64_t);
bool vsp_wanted(uint64_t, uint64_t *);
bool vsp_write_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
