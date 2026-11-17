/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SYNC_QUEUE_H
#define VIVE_FFMPEG_SYNC_QUEUE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffmpeg_sq_offset(uint64_t frame, uint64_t samples);
bool vive_ffmpeg_sq_aligned(uint64_t sq, uint64_t frame, uint64_t *result);
bool vive_ffmpeg_sq_samples(uint64_t sq, uint64_t st, uint64_t dst, uint64_t n, uint64_t *result);
bool vive_ffmpeg_sq_receive_one(uint64_t sq, uint64_t idx, uint64_t dst, uint64_t eof, uint64_t again, uint64_t *result);
bool vive_ffmpeg_sq_receive_any(uint64_t sq, uint64_t idx, uint64_t dst, uint64_t eof, uint64_t again, uint64_t *result);
bool vive_ffmpeg_sq_receive(uint64_t sq, uint64_t idx, uint64_t dst, uint64_t again, uint64_t *result);
bool vive_ffmpeg_sq_end(uint64_t sq, uint64_t item, uint64_t n, uint64_t *value);
bool vive_ffmpeg_sq_timebase(uint64_t stream, uint64_t tb);
bool vive_ffmpeg_sq_send(uint64_t sq, uint64_t idx, uint64_t item, uint64_t eof, uint64_t *result);
bool vive_ffmpeg_sq_alloc(uint64_t type, uint64_t duration, uint64_t logctx, uint64_t *result);
bool vive_ffmpeg_sq_stream(uint64_t sq, uint64_t limiting, uint64_t nomem, uint64_t *result);
bool vive_ffmpeg_sq_limits(uint64_t sq, uint64_t index, uint64_t value, uint64_t audio);
bool vive_ffmpeg_sq_free(uint64_t sq, uint64_t target);
bool vive_ffmpeg_sq_finish(uint64_t sq, uint64_t index);
bool vive_ffmpeg_sq_update_ts(uint64_t sq, uint64_t index, uint64_t stamp);
bool vive_ffmpeg_sq_heartbeat(uint64_t sq, uint64_t requested, uint64_t *result);

bool vsq_rx_layout(uint64_t frame, uint64_t *planar, uint64_t *channels, uint64_t *bytes, uint64_t *fixed);
bool vsq_rx_count(uint64_t frame, uint64_t *n);
bool vsq_rx_offset_plane(uint64_t frame, uint64_t i, uint64_t offset, uint64_t mirror);
bool vsq_rx_offset_shape(uint64_t frame, uint64_t n, uint64_t offset);
bool vsq_rx_alignment(uint64_t sq, uint64_t frame, uint64_t *address, uint64_t *line, uint64_t *mask);
bool vsq_rx_peek(uint64_t st, uint64_t *item);
bool vsq_rx_aligned(uint64_t sq, uint64_t frame, uint64_t *yes);
bool vsq_rx_ref(uint64_t dst, uint64_t src, uint64_t *code);
bool vsq_rx_set_count(uint64_t frame, uint64_t n);
bool vsq_rx_offset(uint64_t frame, uint64_t n);
bool vsq_rx_subtract(uint64_t st, uint64_t n);
bool vsq_rx_copy_layout(uint64_t dst, uint64_t src, uint64_t *code);
bool vsq_rx_prepare(uint64_t dst, uint64_t src, uint64_t n);
bool vsq_rx_buffer(uint64_t dst, uint64_t *code);
bool vsq_rx_properties(uint64_t dst, uint64_t src, uint64_t *code);
bool vsq_rx_copy_samples(uint64_t dst, uint64_t src, uint64_t i, uint64_t n);
bool vsq_rx_drain(uint64_t st);
bool vsq_rx_duration(uint64_t frame, uint64_t n);
bool vsq_rx_unref(uint64_t frame);
bool vsq_rx_readable(uint64_t st, uint64_t *n);
bool vsq_rx_request(uint64_t st, uint64_t *fixed, uint64_t *queued, uint64_t *finished);
bool vsq_rx_queue_limits(uint64_t sq, uint64_t *head, uint64_t *limiting, uint64_t *finished);
bool vsq_rx_compare_head(uint64_t sq, uint64_t idx, uint64_t ts, uint64_t head, uint64_t *order);
bool vsq_rx_read_samples(uint64_t sq, uint64_t st, uint64_t dst, uint64_t n, uint64_t *code);
bool vsq_rx_read_whole(uint64_t sq, uint64_t st, uint64_t dst);
bool vsq_rx_received(uint64_t sq, uint64_t idx, uint64_t dst, uint64_t head);
bool vsq_rx_receive_one(uint64_t sq, uint64_t index, uint64_t dst, uint64_t *code);
bool vsq_rx_receive_any(uint64_t sq, uint64_t index, uint64_t dst, uint64_t *code);
bool vsq_rx_heartbeat(uint64_t sq, uint64_t idx, uint64_t *fired);
bool vsq_item_clock(uint64_t sq, uint64_t item, uint64_t *stamp, uint64_t *duration);
bool vsq_sample_clock(uint64_t item, uint64_t samples, uint64_t *stamp, uint64_t *duration);
bool vsq_stream_clock(uint64_t stream, uint64_t *ts, uint64_t *tb);
bool vsq_same_base(uint64_t a, uint64_t b, uint64_t *equal);
bool vsq_changing_clock(uint64_t stream);
bool vsq_new_clock(uint64_t stream, uint64_t tb);
bool vsq_set_stamp(uint64_t stream, uint64_t ts);
bool vsq_stream_at(uint64_t sq, uint64_t index, uint64_t *stream);
bool vsq_ended(uint64_t stream, uint64_t *yes);
bool vsq_eof_log(uint64_t sq, uint64_t index);
bool vsq_finish_stream(uint64_t sq, uint64_t index);
bool vsq_update_base(uint64_t sq, uint64_t st, uint64_t item);
bool vsq_sample_count(uint64_t sq, uint64_t item, uint64_t *n);
bool vsq_set_sample_ticks(uint64_t item, uint64_t n);
bool vsq_send_log(uint64_t sq, uint64_t i, uint64_t ts);
bool vsq_enqueue(uint64_t st, uint64_t item, uint64_t *code);
bool vsq_update(uint64_t sq, uint64_t index, uint64_t ts);
bool vsq_sent_samples(uint64_t st, uint64_t n, uint64_t *samples, uint64_t *frames, uint64_t *fixed, uint64_t *maximum);
bool vsq_sent_frames(uint64_t st, uint64_t count);
bool vsq_limit_log(uint64_t sq, uint64_t i, uint64_t max);
bool vsq_new_queue(uint64_t *q);
bool vsq_init_queue(uint64_t sq, uint64_t type, uint64_t us, uint64_t logctx);
bool vsq_append_stream(uint64_t sq, uint64_t *st, uint64_t *index);
bool vsq_fifo_alloc(uint64_t sq, uint64_t st, uint64_t *ok);
bool vsq_publish_stream(uint64_t sq, uint64_t st, uint64_t limiting);
bool vsq_set_max(uint64_t st, uint64_t max, uint64_t *sent);
bool vsq_cpu_align(uint64_t *alignment);
bool vsq_audio_size(uint64_t sq, uint64_t st, uint64_t size, uint64_t mask);
bool vsq_fifo_free(uint64_t sq, uint64_t i);
bool vsq_free_queue(uint64_t sq, uint64_t target);
bool vsq_stream_count(uint64_t sq, uint64_t *n);
bool vsq_state(uint64_t sq, uint64_t i, uint64_t *pts, uint64_t *tb, uint64_t *limiting, uint64_t *finished);
bool vsq_queue_state(uint64_t sq, uint64_t *head, uint64_t *ended);
bool vsq_compare(uint64_t a, uint64_t ta, uint64_t b, uint64_t tb, uint64_t *order);
bool vsq_rescale(uint64_t value, uint64_t from, uint64_t to, uint64_t *scaled);
bool vsq_timebase_us(uint64_t *tb);
bool vsq_mark_stream(uint64_t sq, uint64_t i, uint64_t secondary);
bool vsq_mark_queue(uint64_t sq);
bool vsq_set_head(uint64_t sq, uint64_t i, uint64_t finished);
bool vsq_set_timestamp(uint64_t sq, uint64_t i, uint64_t value);
bool vsq_assert_limiting(uint64_t sq);
bool vsq_seed_head(uint64_t sq, uint64_t first);
bool vsq_size_limit(uint64_t sq, uint64_t *duration);
bool vsq_peek(uint64_t sq, uint64_t i, uint64_t index, uint64_t *ok, uint64_t *item);
bool vsq_end_timestamp(uint64_t sq, uint64_t item, uint64_t count, uint64_t *end);
bool vsq_heartbeat_log(uint64_t sq, uint64_t i, uint64_t ts);

#endif
