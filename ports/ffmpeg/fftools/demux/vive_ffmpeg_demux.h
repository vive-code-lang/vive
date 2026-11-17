/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DEMUX_H
#define VIVE_FFMPEG_DEMUX_H
#include <stdbool.h>
#include <stdint.h>

bool ffdi_count(uint64_t, uint64_t *);
bool ffdi_dispatch(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffdi_error(uint64_t, uint64_t, uint64_t);
bool ffdi_filtered(uint64_t, uint64_t *);
bool ffdi_heartbeat(uint64_t, uint64_t, uint64_t *);
bool ffdi_heartbeat_info(uint64_t, uint64_t *, uint64_t *);
bool ffdi_heartbeat_target(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ffdi_pull(uint64_t, uint64_t *);
bool ffdi_push(uint64_t, uint64_t, uint64_t *);
bool ffdi_rescale(uint64_t);
bool ffdi_reset(uint64_t);
bool ffdi_select(uint64_t, uint64_t);
bool ffdi_unref(uint64_t, uint64_t);
bool ffdm_begin(uint64_t);
bool ffdm_corrupt(uint64_t);
bool ffdm_failed(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ffdm_flush(uint64_t, uint64_t *);
bool ffdm_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffdm_initialize(uint64_t, uint64_t *);
bool ffdm_process(uint64_t, uint64_t *, uint64_t *);
bool ffdm_rate(uint64_t, uint64_t *);
bool ffdm_read(uint64_t, uint64_t *);
bool ffdm_release(uint64_t);
bool ffdm_seek(uint64_t, uint64_t *);
bool ffdm_send(uint64_t, uint64_t, uint64_t *);
bool ffdm_send_loop(uint64_t, uint64_t *);
bool ffdm_skip(uint64_t);
bool ffdm_sleep(void);
bool ffdm_unref(uint64_t);
bool ffdm_wait_rate(uint64_t);
bool vive_ffmpeg_demux_flush(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_ffmpeg_demux_send(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_ffmpeg_demux_worker(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
#endif
