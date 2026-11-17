/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AUDIO_DELAY_H
#define VIVE_FFMPEG_AUDIO_DELAY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "delay_options_api.h"

bool vive_adelay_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_adelay_rearrange(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_adelay_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool vdl_downstream(uint64_t, uint64_t *);
bool vdl_stop_input(uint64_t, uint64_t);
bool vdl_consume(uint64_t, uint64_t *, uint64_t *);
bool vdl_current_input(uint64_t, uint64_t *, uint64_t *);
bool vdl_acknowledge(uint64_t, uint64_t *, uint64_t *);
bool vdl_at_eof(uint64_t);
bool vdl_set_eof(uint64_t, uint64_t);
bool vdl_wants_frame(uint64_t);
bool vdl_request(uint64_t);
bool vdl_rescale_pts(uint64_t, uint64_t, uint64_t *);
bool vdl_read_pts(uint64_t, uint64_t *);
bool vdl_clock_set(uint64_t, uint64_t);
bool vdl_stamp(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vdl_blank(uint64_t, uint64_t, uint64_t *);
bool vdl_silence(uint64_t, uint64_t);
bool vdl_remaining(uint64_t, uint64_t, uint64_t);
bool vdl_copy_shell(uint64_t, uint64_t, uint64_t *);
bool vdl_clear_pending(uint64_t);
bool vdl_row(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdl_release_shell(uint64_t);
bool vdl_send_shell(uint64_t, uint64_t, uint64_t *);
bool vdl_release_history(uint64_t, uint64_t);
bool vdl_release_channels(uint64_t);
bool vive_adelay_uninit(uint64_t, uint64_t);
#endif
