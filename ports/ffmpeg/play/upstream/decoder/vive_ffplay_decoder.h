/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_DECODER_H
#define VIVE_FFPLAY_DECODER_H
#include <stdbool.h>
#include <stdint.h>

bool vive_ffplay_decoder_init(uint64_t decoder, uint64_t codec, uint64_t queue, uint64_t cond, uint64_t nomem, uint64_t *status);
bool vive_ffplay_decoder_destroy(uint64_t decoder);
bool vive_ffplay_decoder_abort(uint64_t decoder, uint64_t frames);
bool vive_ffplay_decoder_start(uint64_t decoder, uint64_t job, uint64_t nomem, uint64_t *status);
bool vive_ffplay_decoder_video_pts(uint64_t reorder, uint64_t current, uint64_t best, uint64_t dts, uint64_t *pts);
bool vive_ffplay_decoder_frame(uint64_t decoder, uint64_t target, uint64_t sub, uint64_t reorder, uint64_t again, uint64_t end, uint64_t nomem, uint64_t *status);

bool ffplay_dec_blank(uint64_t decoder);
bool ffplay_dec_allocate_packet(uint64_t decoder);
bool ffplay_dec_bind(uint64_t decoder, uint64_t codec, uint64_t queue, uint64_t cond, uint64_t start, uint64_t serial);
bool ffplay_dec_release_packet(uint64_t decoder);
bool ffplay_dec_release_codec(uint64_t decoder);
bool ffplay_dec_start_queue(uint64_t decoder);
bool ffplay_dec_abort_queue(uint64_t decoder);
bool ffplay_dec_notify_frames(uint64_t queue);
bool ffplay_dec_join(uint64_t decoder);
bool ffplay_dec_flush_queue(uint64_t decoder);
bool ffplay_dec_launch(uint64_t job);
bool ffplay_dec_launch_error(void);
bool ffplay_dec_serials(uint64_t decoder, uint64_t *queue_serial, uint64_t *packet_serial);
bool ffplay_dec_aborted(uint64_t decoder, uint64_t *stop);
bool ffplay_dec_kind(uint64_t decoder, uint64_t *media);
bool ffplay_dec_receive(uint64_t decoder, uint64_t frame, uint64_t *code);
bool ffplay_dec_video_times(uint64_t frame, uint64_t *current, uint64_t *best, uint64_t *dts);
bool ffplay_dec_audio_times(uint64_t decoder, uint64_t frame, uint64_t *current, uint64_t *rate, uint64_t *n, uint64_t *d, uint64_t *predicted, uint64_t *next_n, uint64_t *next_d, uint64_t *samples);
bool ffplay_dec_set_pts(uint64_t frame, uint64_t pts);
bool ffplay_dec_set_predicted(uint64_t decoder, uint64_t pts, uint64_t n, uint64_t d);
bool ffplay_dec_set_finished(uint64_t decoder, uint64_t sequence);
bool ffplay_dec_flush_codec(uint64_t decoder);
bool ffplay_dec_packet_count(uint64_t decoder, uint64_t *count);
bool ffplay_dec_signal_empty(uint64_t decoder);
bool ffplay_dec_pending(uint64_t decoder, uint64_t *flag);
bool ffplay_dec_set_pending(uint64_t decoder, uint64_t flag);
bool ffplay_dec_next_packet(uint64_t decoder, uint64_t *code);
bool ffplay_dec_initial_clock(uint64_t decoder, uint64_t *pts, uint64_t *n, uint64_t *d);
bool ffplay_dec_unref(uint64_t decoder);
bool ffplay_dec_subtitle(uint64_t decoder, uint64_t sub, uint64_t *status, uint64_t *received);
bool ffplay_dec_has_data(uint64_t decoder, uint64_t *yes);
bool ffplay_dec_storage(uint64_t decoder, uint64_t *buffered, uint64_t *tagged);
bool ffplay_dec_tag_position(uint64_t decoder);
bool ffplay_dec_send(uint64_t decoder, uint64_t *status);
bool ffplay_dec_again_error(uint64_t decoder);
#endif
