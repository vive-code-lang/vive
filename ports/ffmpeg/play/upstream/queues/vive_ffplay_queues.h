/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_QUEUES_H
#define VIVE_FFPLAY_QUEUES_H
#include <stdbool.h>
#include <stdint.h>

bool vive_ffplay_pq_init(uint64_t queue, uint64_t nomem, uint64_t *rc);
bool vive_ffplay_pq_put(uint64_t queue, uint64_t input, uint64_t *status);
bool vive_ffplay_pq_put_null(uint64_t queue, uint64_t pkt, uint64_t stream, uint64_t *status);
bool vive_ffplay_pq_flush(uint64_t queue);
bool vive_ffplay_pq_destroy(uint64_t queue);
bool vive_ffplay_pq_abort(uint64_t queue);
bool vive_ffplay_pq_start(uint64_t queue);
bool vive_ffplay_pq_get(uint64_t queue, uint64_t dst, uint64_t block, uint64_t serial_out, uint64_t *status);
bool vive_ffplay_fq_init(uint64_t queue, uint64_t packets, uint64_t requested, uint64_t keep, uint64_t limit, uint64_t nomem, uint64_t *status);
bool vive_ffplay_fq_destroy(uint64_t queue);
bool vive_ffplay_fq_signal(uint64_t queue);
bool vive_ffplay_fq_peek(uint64_t queue, uint64_t ahead, uint64_t *frame);
bool vive_ffplay_fq_last(uint64_t queue, uint64_t *frame);
bool vive_ffplay_fq_available(uint64_t size, uint64_t shown, uint64_t *result);
bool vive_ffplay_fq_wait(uint64_t queue, uint64_t writing, uint64_t *frame);
bool vive_ffplay_fq_push(uint64_t queue);
bool vive_ffplay_fq_next(uint64_t queue);
bool vive_ffplay_fq_last_pos(uint64_t queue, uint64_t *position);

bool ffplay_q_lock(uint64_t mutex);
bool ffplay_q_unlock(uint64_t mutex);
bool ffplay_q_signal(uint64_t cond);
bool ffplay_q_wait(uint64_t cond, uint64_t mutex);
bool ffplay_q_destroy_mutex(uint64_t mutex);
bool ffplay_q_destroy_cond(uint64_t cond);
bool ffplay_pq_blank(uint64_t queue);
bool ffplay_pq_allocate_fifo(uint64_t queue);
bool ffplay_pq_free_fifo(uint64_t queue);
bool ffplay_pq_fifo_present(uint64_t queue,uint64_t *yes);
bool ffplay_pq_new_mutex(uint64_t queue);
bool ffplay_pq_new_cond(uint64_t queue);
bool ffplay_pq_sync(uint64_t queue, uint64_t *mutex, uint64_t *cond);
bool ffplay_pq_aborted(uint64_t queue, uint64_t *flag);
bool ffplay_pq_abort_flag(uint64_t queue, uint64_t flag);
bool ffplay_pq_serial(uint64_t queue, uint64_t *value);
bool ffplay_pq_set_serial(uint64_t queue, uint64_t value);
bool ffplay_pq_counts(uint64_t queue, uint64_t *count, uint64_t *bytes, uint64_t *ticks);
bool ffplay_pq_set_counts(uint64_t queue, uint64_t count, uint64_t bytes, uint64_t ticks);
bool ffplay_pq_push(uint64_t queue, uint64_t pkt, uint64_t sequence, uint64_t *status);
bool ffplay_pq_pop(uint64_t queue, uint64_t *pkt, uint64_t *sequence);
bool ffplay_q_packet_new(uint64_t *pkt);
bool ffplay_q_packet_unref(uint64_t pkt);
bool ffplay_q_packet_move(uint64_t dst, uint64_t src);
bool ffplay_q_packet_free(uint64_t pkt);
bool ffplay_q_packet_stream(uint64_t pkt, uint64_t stream);
bool ffplay_q_publish_serial(uint64_t address, uint64_t sequence);
bool ffplay_q_packet_extent(uint64_t pkt, uint64_t *payload, uint64_t *node, uint64_t *duration);
bool ffplay_fq_blank(uint64_t queue);
bool ffplay_fq_new_mutex(uint64_t queue);
bool ffplay_fq_new_cond(uint64_t queue);
bool ffplay_fq_sync(uint64_t queue, uint64_t *mutex, uint64_t *cond);
bool ffplay_fq_config(uint64_t queue, uint64_t packets, uint64_t maximum, uint64_t keep);
bool ffplay_fq_new_frame(uint64_t queue, uint64_t index);
bool ffplay_fq_free_frame(uint64_t queue, uint64_t index);
bool ffplay_fq_frame(uint64_t queue, uint64_t index, uint64_t *frame);
bool ffplay_fq_unref_pixels(uint64_t frame);
bool ffplay_fq_unref_subtitle(uint64_t frame);
bool ffplay_fq_max(uint64_t queue, uint64_t *n);
bool ffplay_fq_count(uint64_t queue, uint64_t *n);
bool ffplay_fq_set_count(uint64_t queue, uint64_t n);
bool ffplay_fq_read(uint64_t queue, uint64_t *n);
bool ffplay_fq_write(uint64_t queue, uint64_t *n);
bool ffplay_fq_set_read(uint64_t queue, uint64_t n);
bool ffplay_fq_set_write(uint64_t queue, uint64_t n);
bool ffplay_fq_shown(uint64_t queue, uint64_t *n);
bool ffplay_fq_mark_shown(uint64_t queue);
bool ffplay_fq_keep_last(uint64_t queue, uint64_t *n);
bool ffplay_fq_packets(uint64_t queue, uint64_t *packets);
bool ffplay_fq_serial(uint64_t frame, uint64_t *n);
bool ffplay_fq_pos(uint64_t frame, uint64_t *n);
#endif
