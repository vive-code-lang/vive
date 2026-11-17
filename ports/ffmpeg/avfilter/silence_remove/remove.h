/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SILENCE_REMOVE_H
#define VIVE_FFMPEG_SILENCE_REMOVE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_remove_activate(uint64_t, uint64_t, uint64_t *);
bool vive_remove_init(uint64_t, uint64_t *, uint64_t *);
bool vive_remove_config(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_remove_stage(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_remove_storage(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_silence_remove_ack(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_silence_remove_clock(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_silence_remove_consume(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_silence_remove_end_input(uint64_t, uint64_t);
bool ff_vive_silence_remove_end_output(uint64_t, uint64_t, uint64_t);
bool ff_vive_silence_remove_free(uint64_t);
bool ff_vive_silence_remove_new_output(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_silence_remove_options(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_silence_remove_output_status(uint64_t, uint64_t *);
bool ff_vive_silence_remove_ready(uint64_t);
bool ff_vive_silence_remove_remember(uint64_t, uint64_t);
bool ff_vive_silence_remove_request(uint64_t);
bool ff_vive_silence_remove_run_stage(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_silence_remove_send(uint64_t, uint64_t, uint64_t *);
bool ff_vive_silence_remove_set_samples(uint64_t, uint64_t);
bool ff_vive_silence_remove_timestamp(uint64_t, uint64_t);
bool ff_vive_silence_remove_wanted(uint64_t);
#endif
