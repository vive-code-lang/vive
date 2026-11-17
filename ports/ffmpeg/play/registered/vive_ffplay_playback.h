/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_PLAYBACK_H
#define VIVE_FFPLAY_PLAYBACK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_play_callback_silence_size(uint64_t, uint64_t, uint64_t *);
bool vive_play_callback_span(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t *, uint64_t *);
bool vive_play_callback_copy_bytes(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_play_callback_clear_bytes(uint8_t *, size_t);
bool vive_play_callback_clock_values(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_play_subtitle_visible(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_play_subtitle_expired(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_play_subtitle_clip(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_play_subtitle_clear(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool vive_play_callback_fill(uint64_t sink, uint64_t demand);
bool vive_ffplay_callback_start(uint64_t sink);
bool vive_ffplay_callback_buffer(uint64_t sink, uint64_t *index, uint64_t *size);
bool vive_ffplay_callback_decode(uint64_t sink, uint64_t *size);
bool vive_ffplay_callback_visual(uint64_t sink);
bool vive_ffplay_callback_samples(uint64_t sink, uint64_t size);
bool vive_ffplay_callback_accept(uint64_t sink, uint64_t size);
bool vive_ffplay_callback_silence(uint64_t sink);
bool vive_ffplay_callback_span(uint64_t sink, uint64_t remaining, uint64_t *count, uint64_t *full);
bool vive_ffplay_callback_copy(uint64_t sink, uint64_t count);
bool vive_ffplay_callback_clear(uint64_t sink, uint64_t count);
bool vive_ffplay_callback_audible(uint64_t sink);
bool vive_ffplay_callback_mix(uint64_t sink, uint64_t count);
bool vive_ffplay_callback_advance(uint64_t sink, uint64_t count);
bool vive_ffplay_callback_clock(uint64_t sink);
bool vive_ffplay_callback_sync(uint64_t sink);

bool vive_play_background_draw(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t);
bool vive_ffplay_bg_blend(uint64_t, uint64_t *);
bool vive_ffplay_bg_type(uint64_t, uint64_t *);
bool vive_ffplay_bg_rect(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ffplay_bg_color(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ffplay_bg_fill(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ffplay_bg_disable(uint64_t);

bool vive_ffplay_bitmap_canvas(uint64_t, uint64_t, uint64_t);
bool vive_ffplay_bitmap_alloc(uint64_t);
bool vive_ffplay_bitmap_count(uint64_t, uint64_t *);
bool vive_ffplay_bitmap_clip(uint64_t, uint64_t);
bool vive_ffplay_bitmap_cache(uint64_t);
bool vive_ffplay_bitmap_error(void);
bool vive_ffplay_bitmap_lock(uint64_t);
bool vive_ffplay_bitmap_scale(uint64_t);
bool vive_ffplay_bitmap_unlock(uint64_t);
bool vive_ffplay_bitmap_uploaded(uint64_t);
bool vive_ffplay_bitmap_copy(uint64_t);

bool vive_play_cli_input(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_play_cli_codec(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_play_cli_format(uint64_t, uint64_t, uint64_t *);
bool vive_ffplay_cli_release(uint64_t);
bool vive_ffplay_cli_duplicate(uint64_t, uint64_t, uint64_t);
bool vive_ffplay_cli_format(uint64_t);
bool vive_ffplay_cli_report(uint64_t, uint64_t, uint64_t);

bool vive_play_yuv_mode(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ffplay_yuv_select(uint64_t);
bool vive_ffplay_yuv_upload(uint64_t);
bool vive_ffplay_yuv_published(uint64_t);
bool vive_ffplay_yuv_background(uint64_t);
bool vive_ffplay_yuv_render(uint64_t);
bool vive_ffplay_yuv_reset(uint64_t);

bool vive_play_filter_append(uint64_t, uint64_t, uint64_t *);
bool vive_play_filter_release(uint64_t);
bool vive_play_filter_cycle(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ffplay_filter_grow(uint64_t *);
bool vive_ffplay_filter_duplicate(uint64_t);
bool vive_ffplay_filter_release_slot(uint64_t);
bool vive_ffplay_filter_release_list(void);
bool vive_ffplay_filter_select(uint64_t, uint64_t);
bool vive_ffplay_filter_toggle(uint64_t);

bool vive_play_pump_audio_again(uint64_t, uint64_t, uint64_t);
bool vive_play_pump_submit(uint64_t);
bool vive_play_pump_pull(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_play_pump_delay(uint64_t);
bool vive_ffplay_pump_source(uint64_t, uint64_t *);
bool vive_ffplay_pump_sink(uint64_t, uint64_t *);
bool vive_ffplay_pump_ticks(uint64_t *);
bool vive_ffplay_pump_start_clock(uint64_t, uint64_t);
bool vive_ffplay_pump_finish_serial(uint64_t);
bool vive_ffplay_pump_clear_status(uint64_t);
bool vive_ffplay_pump_previous_clock(uint64_t, uint64_t *);
bool vive_ffplay_pump_write_delay(uint64_t, uint64_t);

bool vive_play_mode_sync(const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_play_mode_show(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ffplay_mode_sync(uint64_t);
bool vive_ffplay_mode_unknown(uint64_t, uint64_t);
bool vive_ffplay_mode_show(uint64_t);
bool vive_ffplay_mode_number(uint64_t, uint64_t, uint64_t *, uint64_t *);

bool vive_ffplay_front_available(uint64_t);
bool vive_ffplay_front_peek(uint64_t, uint64_t *, uint64_t *);
bool vive_ffplay_front_same_generation(uint64_t);
bool vive_ffplay_front_advance(uint64_t);
bool vive_ffplay_front_reset_timer(uint64_t);
bool vive_ffplay_front_playing(uint64_t);
bool vive_ffplay_front_lock(uint64_t);
bool vive_ffplay_front_has_pts(uint64_t);
bool vive_ffplay_front_stamp(uint64_t);
bool vive_ffplay_front_unlock(uint64_t);
bool vive_ffplay_front_force(uint64_t);

bool vive_play_screen_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_play_screen_display(uint64_t, uint64_t);
bool vive_ffplay_screen_default_title(void);
bool vive_ffplay_screen_title(void);
bool vive_ffplay_screen_size(uint64_t, uint64_t);
bool vive_ffplay_screen_position(void);
bool vive_ffplay_screen_full(void);
bool vive_ffplay_screen_enter_full(void);
bool vive_ffplay_screen_show(void);
bool vive_ffplay_screen_publish(uint64_t, uint64_t, uint64_t);
bool vive_ffplay_screen_open(uint64_t);
bool vive_ffplay_screen_clear(void);
bool vive_ffplay_screen_has_audio(uint64_t);
bool vive_ffplay_screen_video_mode(uint64_t);
bool vive_ffplay_screen_has_video(uint64_t);
bool vive_ffplay_screen_audio(uint64_t);
bool vive_ffplay_screen_image(uint64_t);
bool vive_ffplay_screen_present(void);

bool vive_play_spectrum_column(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ffplay_spectrum_lock(uint64_t);
bool vive_ffplay_spectrum_paint(uint64_t);
bool vive_ffplay_spectrum_unlock(uint64_t);
bool vive_ffplay_spectrum_present(uint64_t);
bool vive_ffplay_spectrum_running(uint64_t);
bool vive_ffplay_spectrum_advance(uint64_t);

bool vive_ffplay_retire_current(uint64_t state, uint64_t *uploaded, uint64_t *rectangles);
bool vive_ffplay_retire_lock(uint64_t state, uint64_t index);
bool vive_ffplay_retire_erase(uint64_t state);
bool vive_ffplay_retire_unlock(uint64_t state);
bool vive_ffplay_retire_advance(uint64_t state);

bool vive_ffplay_vis_clock(uint64_t frame, uint64_t *usecs, uint64_t *previous,
                           uint64_t *interval, uint64_t *forced);
bool vive_ffplay_vis_display(uint64_t frame, uint64_t draw, uint64_t now, uint64_t *current,
                             uint64_t *interval, uint64_t *remaining);

bool vive_play_visualizer(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_play_visualizer_store(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_play_visualizer_window(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_play_visualizer_nyquist(uint8_t *, size_t, uint64_t);
bool vive_ffplay_vis_clock_state(uint64_t view, uint64_t *pending, uint64_t *callback);
bool vive_ffplay_vis_elapsed(uint64_t view, uint64_t *now, uint64_t *callback, uint64_t *rate);
bool vive_ffplay_vis_index(uint64_t view, uint64_t *index);
bool vive_ffplay_vis_write_index(uint64_t cursor, uint64_t index);
bool vive_ffplay_vis_remember(uint64_t view, uint64_t index);
bool vive_ffplay_vis_texture(uint64_t view);
bool vive_ffplay_vis_settings(uint64_t view, uint64_t *bits, uint64_t *x);
bool vive_ffplay_vis_set_x(uint64_t view, uint64_t x);
bool vive_ffplay_vis_drop_transform(uint64_t view);
bool vive_ffplay_vis_drop_input(uint64_t view);
bool vive_ffplay_vis_drop_output(uint64_t view);
bool vive_ffplay_vis_set_bits(uint64_t view, uint64_t bits);
bool vive_ffplay_vis_allocate_input(uint64_t view, uint64_t count, uint64_t width);
bool vive_ffplay_vis_allocate_output(uint64_t view, uint64_t count, uint64_t width);
bool vive_ffplay_vis_init_transform(uint64_t view, uint64_t count);
bool vive_ffplay_vis_has_buffers(uint64_t view);
bool vive_ffplay_vis_show_waves(uint64_t view);
bool vive_ffplay_vis_window_into(uint64_t view, uint64_t channel, uint64_t start,
                                uint64_t channels, uint64_t frequencies, uint64_t big);
bool vive_ffplay_vis_transform(uint64_t view, uint64_t channel, uint64_t frequencies);
bool vive_ffplay_vis_column_planes(uint64_t view, uint64_t frequencies, uint64_t channels,
                                  uint64_t right_offset);

bool vive_play_video_refresh(uint64_t frame);
bool vive_ffplay_refresh_paused(uint64_t frame);
bool vive_ffplay_refresh_master_type(uint64_t frame, uint64_t *kind);
bool vive_ffplay_refresh_realtime(uint64_t frame);
bool vive_ffplay_refresh_packets(uint64_t frame, uint64_t audio, uint64_t *active, uint64_t *count);
bool vive_ffplay_refresh_speed(uint64_t frame, uint64_t *value);
bool vive_ffplay_refresh_adjust(uint64_t frame, uint64_t value);
bool vive_ffplay_refresh_visual(uint64_t frame, uint64_t *handle, uint64_t *disabled,
                               uint64_t *video, uint64_t *audio);
bool vive_ffplay_refresh_video(uint64_t frame);
bool vive_ffplay_refresh_front(uint64_t frame, uint64_t *handle);
bool vive_ffplay_refresh_preceding(uint64_t frame, uint64_t *duration);
bool vive_ffplay_refresh_delay(uint64_t frame, uint64_t duration, uint64_t *delay);
bool vive_ffplay_refresh_ticks(uint64_t *value);
bool vive_ffplay_refresh_schedule(uint64_t frame, uint64_t delay, uint64_t now, uint64_t *timer,
                                 uint64_t *remaining, uint64_t *state);
bool vive_ffplay_refresh_set_timer(uint64_t frame, uint64_t timer);
bool vive_ffplay_refresh_deadline(uint64_t frame, uint64_t remaining);
bool vive_ffplay_refresh_following(uint64_t frame, uint64_t *duration);
bool vive_ffplay_refresh_drop_mode(uint64_t frame, uint64_t *step, uint64_t *policy);
bool vive_ffplay_refresh_late(uint64_t frame, uint64_t step, uint64_t policy, uint64_t video_master,
                             uint64_t now, uint64_t duration, uint64_t *drop);
bool vive_ffplay_refresh_discard(uint64_t frame);
bool vive_ffplay_refresh_subtitle(uint64_t frame, uint64_t *handle);
bool vive_ffplay_refresh_stepping(uint64_t frame);
bool vive_ffplay_refresh_toggle_pause(uint64_t frame);
bool vive_ffplay_refresh_visible(uint64_t frame, uint64_t *disabled, uint64_t *force,
                                uint64_t *video, uint64_t *shown);
bool vive_ffplay_refresh_display(uint64_t frame);
bool vive_ffplay_refresh_clear_force(uint64_t frame);
bool vive_ffplay_refresh_status_mode(uint64_t *mode);
bool vive_ffplay_refresh_last_status(uint64_t *previous);
bool vive_ffplay_refresh_status_streams(uint64_t frame, uint64_t *audio, uint64_t *video,
                                      uint64_t *aq, uint64_t *vq, uint64_t *sq);
bool vive_ffplay_refresh_read_clock(uint64_t frame, uint64_t source, uint64_t *bits);
bool vive_ffplay_refresh_drops(uint64_t frame, uint64_t *early, uint64_t *late);
bool vive_ffplay_refresh_log_level(uint64_t *level, uint64_t *info);
bool vive_ffplay_refresh_report(uint64_t frame, uint64_t master, uint64_t difference, uint64_t label,
                               uint64_t dropped, uint64_t aq, uint64_t vq, uint64_t sq, uint64_t direct);
bool vive_ffplay_refresh_remember(uint64_t now);

bool vive_play_image(uint64_t image);
bool vive_ffplay_image_begin(uint64_t handle);
bool vive_ffplay_image_layout(uint64_t handle);
bool vive_ffplay_image_vulkan(void);
bool vive_ffplay_image_render_vulkan(uint64_t handle);
bool vive_ffplay_image_subtitles(uint64_t handle);
bool vive_ffplay_image_cue(uint64_t handle, uint64_t *video_pts, uint64_t *subtitle_pts, uint64_t *start);
bool vive_ffplay_image_bitmap(uint64_t handle, uint64_t *upload, uint64_t *done, uint64_t *width,
                             uint64_t *height, uint64_t *video_width, uint64_t *video_height);
bool vive_ffplay_image_color(uint64_t handle, uint64_t *display, uint64_t *uploaded);
bool vive_ffplay_image_overlay_mode(uint64_t handle, uint64_t *state, uint64_t *onepass);
bool vive_ffplay_image_geometry(uint64_t handle, uint64_t *x, uint64_t *y, uint64_t *width,
                               uint64_t *height, uint64_t *source_width, uint64_t *source_height,
                               uint64_t *count);
bool vive_ffplay_image_rectangle(uint64_t handle, uint64_t index, uint64_t *x, uint64_t *y,
                                uint64_t *width, uint64_t *height);
bool vive_ffplay_image_render_rect(uint64_t handle, uint64_t index, uint64_t x, uint64_t y,
                                  uint64_t width, uint64_t height);

#endif
