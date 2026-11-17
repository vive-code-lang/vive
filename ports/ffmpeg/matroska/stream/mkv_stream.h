/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_STREAM_H
#define VIVE_MKV_STREAM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_stream_probe(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_stream_reset(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_stream_resync(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_stream_track(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_stream_cluster(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_stream_packet(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_stream_close(uint64_t, uint64_t, uint64_t *);

bool ff_vive_mkv_s_block(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_s_byte(uint64_t, uint64_t *);
bool ff_vive_mkv_s_child(uint64_t, uint64_t *);
bool ff_vive_mkv_s_clear(uint64_t);
bool ff_vive_mkv_s_clear_queue(uint64_t);
bool ff_vive_mkv_s_deliver(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_s_depth(uint64_t, uint64_t *);
bool ff_vive_mkv_s_dispatch(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_s_done(uint64_t);
bool ff_vive_mkv_s_earliest(uint64_t, uint64_t *);
bool ff_vive_mkv_s_eof(uint64_t, uint64_t *);
bool ff_vive_mkv_s_error(uint64_t, uint64_t *);
bool ff_vive_mkv_s_free_audio(uint64_t);
bool ff_vive_mkv_s_free_segment(uint64_t);
bool ff_vive_mkv_s_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_s_open(uint64_t, uint64_t *);
bool ff_vive_mkv_s_open_segment(uint64_t);
bool ff_vive_mkv_s_prefix(uint64_t, uint64_t *);
bool ff_vive_mkv_s_read_cluster(uint64_t, uint64_t *);
bool ff_vive_mkv_s_reset(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_s_resync(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_s_save_pos(uint64_t, uint64_t);
bool ff_vive_mkv_s_seek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_s_segment(uint64_t, uint64_t *);
bool ff_vive_mkv_s_start(uint64_t, uint64_t);
bool ff_vive_mkv_s_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_s_tell(uint64_t, uint64_t *);
bool ff_vive_mkv_s_track_row(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
