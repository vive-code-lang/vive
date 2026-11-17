/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_INPUT_PACKETS_H
#define VIVE_FFMPEG_INPUT_PACKETS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffmpeg_ip_report_stream(uint64_t demux, uint64_t packet);
bool vive_ffmpeg_ip_process(uint64_t demux, uint64_t packet, uint64_t flags, uint64_t no_memory, uint64_t eof_flag, uint64_t *result);
bool vive_ffmpeg_ip_send(uint64_t demux, uint64_t stream, uint64_t packet, uint64_t flags, uint64_t description, uint64_t eof, uint64_t exit_code, uint64_t *result);
bool vive_ffmpeg_ip_programs(uint64_t file, uint64_t all, uint64_t normal);
bool vive_ffmpeg_ip_thread_init(uint64_t thread, uint64_t no_memory, uint64_t *result);
bool vive_ffmpeg_ip_thread_release(uint64_t thread);
bool vive_ffmpeg_ip_readrate(uint64_t demux);
bool vive_ffmpeg_ip_loop_seek(uint64_t demux, uint64_t end, uint64_t *result);
bool vive_ffmpeg_ip_dts(uint64_t stream, uint64_t packet, uint64_t frame, uint64_t audio, uint64_t video, uint64_t *result);
bool vive_ffmpeg_ip_fix(uint64_t demux, uint64_t packet, uint64_t frame, uint64_t *result);

bool vip_warning_index(uint64_t demux, uint64_t packet, uint64_t *index, uint64_t *warned);
bool vip_new_stream(uint64_t demux, uint64_t packet, uint64_t next);
bool vip_packet_data(uint64_t packet, uint64_t *frame);
bool vip_fix_timestamps(uint64_t demux, uint64_t packet, uint64_t frame, uint64_t *code);
bool vip_packet_limits(uint64_t demux, uint64_t packet, uint64_t *recording, uint64_t *copy, uint64_t *zero, uint64_t *start, uint64_t *effective, uint64_t *dts);
bool vip_copy_eof(uint64_t flags, uint64_t bit);
bool vip_packet_counters(uint64_t demux, uint64_t packet, uint64_t *stream, uint64_t *bytes, uint64_t *packets, uint64_t *size);
bool vip_publish_packet(uint64_t stream, uint64_t bytes, uint64_t packets, uint64_t frame);
bool vip_debug_enabled(uint64_t *enabled);
bool vip_log_packet(uint64_t demux, uint64_t packet);
bool vip_dispatch_packet(uint64_t demux, uint64_t stream, uint64_t packet, uint64_t flags, uint64_t *code);
bool vip_finish_stream(uint64_t demux, uint64_t stream, uint64_t packet, uint64_t *finished, uint64_t *used);
bool vip_all_finished(uint64_t demux);
bool vip_send_error(uint64_t demux, uint64_t description, uint64_t code);
bool vip_program_count(uint64_t file, uint64_t *n);
bool vip_program(uint64_t file, uint64_t index, uint64_t *program, uint64_t *streams);
bool vip_program_discarded(uint64_t file, uint64_t program, uint64_t index, uint64_t *value);
bool vip_discard_program(uint64_t program, uint64_t disposition);
bool vip_clear_thread(uint64_t thread);
bool vip_thread_allocate_packet(uint64_t thread, uint64_t slot, uint64_t *allocated);
bool vip_thread_free_packet(uint64_t thread, uint64_t slot);
bool vip_rate_file(uint64_t demux, uint64_t *copy, uint64_t *zero, uint64_t *effective, uint64_t *start, uint64_t *burst, uint64_t *wall_start, uint64_t *count);
bool vip_rate_stream(uint64_t demux, uint64_t index, uint64_t *stream, uint64_t *discard);
bool vip_rate_clock(uint64_t stream, uint64_t *first, uint64_t *pts, uint64_t *now, uint64_t *previous, uint64_t *resumed, uint64_t *resume_pts);
bool vip_rate_elapsed(uint64_t demux, uint64_t elapsed, uint64_t catchup, uint64_t *scaled);
bool vip_rate_threshold(uint64_t lag, uint64_t previous, uint64_t *bits, uint64_t *threshold);
bool vip_rate_save(uint64_t stream, uint64_t lag, uint64_t now, uint64_t pts);
bool vip_rate_warn(uint64_t demux, uint64_t stream, uint64_t pts, uint64_t lag, uint64_t warned, uint64_t *next);
bool vip_rate_clear(uint64_t stream);
bool vip_rate_sleep(uint64_t delay);
bool vip_seek(uint64_t demux, uint64_t *code);
bool vip_loop_state(uint64_t demux, uint64_t end, uint64_t *greatest, uint64_t *least, uint64_t *final, uint64_t *loops);
bool vip_compare_end(uint64_t demux, uint64_t end, uint64_t *order);
bool vip_set_end(uint64_t demux, uint64_t end);
bool vip_loop_min(uint64_t demux, uint64_t least, uint64_t *scaled);
bool vip_loop_duration(uint64_t demux, uint64_t value);
bool vip_loop_base(uint64_t demux);
bool vip_loop_count(uint64_t demux, uint64_t loops);
bool vip_dts_state(uint64_t stream, uint64_t packet, uint64_t *seen, uint64_t *estimate, uint64_t *next, uint64_t *pts, uint64_t *dts, uint64_t *duration, uint64_t *kind);
bool vip_delayed_start(uint64_t stream, uint64_t *start);
bool vip_packet_us(uint64_t packet, uint64_t value, uint64_t *scaled);
bool vip_first_dts(uint64_t stream, uint64_t value);
bool vip_audio_clock(uint64_t stream, uint64_t *size, uint64_t *rate);
bool vip_audio_duration(uint64_t packet);
bool vip_video_clock(uint64_t stream, uint64_t *forced, uint64_t *nominal);
bool vip_frame_ticks(uint64_t stream, uint64_t us, uint64_t *frames);
bool vip_frame_us(uint64_t stream, uint64_t frames, uint64_t *us);
bool vip_field_parser(uint64_t stream, uint64_t *eligible);
bool vip_repeated_fields(uint64_t stream, uint64_t *n);
bool vip_field_us(uint64_t stream, uint64_t fields, uint64_t *us);
bool vip_publish_dts(uint64_t stream, uint64_t frame, uint64_t current, uint64_t next);
bool vip_begin_fix(uint64_t demux, uint64_t packet, uint64_t *stream, uint64_t *start, uint64_t *done, uint64_t *bits, uint64_t *pts, uint64_t *dts, uint64_t *offset);
bool vip_debug_stamp(uint64_t demux, uint64_t packet, uint64_t stage);
bool vip_from_us(uint64_t packet, uint64_t value, uint64_t *scaled);
bool vip_wrap_done(uint64_t stream, uint64_t value);
bool vip_scale(uint64_t stream, uint64_t value, uint64_t *scaled);
bool vip_loop_offset(uint64_t demux, uint64_t packet, uint64_t *duration, uint64_t *prefer_audio, uint64_t *width);
bool vip_bounds(uint64_t demux, uint64_t *largest, uint64_t *smallest);
bool vip_compare_bound(uint64_t demux, uint64_t packet, uint64_t value, uint64_t choose_max, uint64_t *order);
bool vip_set_bound(uint64_t demux, uint64_t packet, uint64_t value, uint64_t choose_max);
bool vip_packet_times(uint64_t packet, uint64_t pts, uint64_t dts);
bool vip_discontinuity(uint64_t demux, uint64_t stream, uint64_t packet);
bool vip_predict(uint64_t stream, uint64_t packet, uint64_t frame, uint64_t *code);

#endif
