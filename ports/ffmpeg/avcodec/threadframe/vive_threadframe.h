/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_THREADFRAME_H
#define VIVE_FFMPEG_THREADFRAME_H
#include <stdbool.h>
#include <stdint.h>

bool ff_tf_copy_owners(uint64_t target, uint64_t source);
bool ff_tf_bind_owner(uint64_t target, uint64_t ctx);
bool ff_tf_raw_frame(uint64_t target, uint64_t *frame);
bool ff_tf_retain_frame(uint64_t target, uint64_t source, uint64_t *rc);
bool ff_tf_replace_frame(uint64_t target, uint64_t source, uint64_t *rc);
bool ff_tf_source_progress(uint64_t target, uint64_t source, uint64_t *present);
bool ff_tf_retain_progress(uint64_t target, uint64_t source);
bool ff_tf_replace_progress(uint64_t target, uint64_t source);
bool ff_tf_drop_progress(uint64_t target);
bool ff_tf_release_frame(uint64_t frame);
bool ff_tf_raw_buffer(uint64_t ctx, uint64_t frame, uint64_t flags, uint64_t *rc);
bool ff_tf_active(uint64_t ctx, uint64_t *enabled);
bool ff_tf_context_hook(uint64_t ctx, uint64_t *present);
bool ff_tf_worker(uint64_t ctx, uint64_t *thread);
bool ff_tf_setting_up(uint64_t thread, uint64_t *setup);
bool ff_tf_lock(uint64_t mutex);
bool ff_tf_unlock(uint64_t mutex);
bool ff_tf_wait(uint64_t cond, uint64_t mutex);
bool ff_tf_broadcast(uint64_t cond);
bool ff_tf_buffer_mutex(uint64_t thread, uint64_t *mutex);
bool ff_tf_progress_sync(uint64_t thread, uint64_t *mutex, uint64_t *cond);
bool ff_tf_progress_ptr(uint64_t target, uint64_t *ptr);
bool ff_tf_progress_load(uint64_t ptr, uint64_t field, uint64_t acquire, uint64_t *value);
bool ff_tf_progress_store(uint64_t ptr, uint64_t field, uint64_t value);
bool ff_tf_owning_worker(uint64_t target, uint64_t field, uint64_t *thread);
bool ff_tf_debug_thread(uint64_t thread, uint64_t *enabled);
bool ff_tf_trace(uint64_t target, uint64_t ptr, uint64_t field, uint64_t target_value, uint64_t waiting);
bool ff_tf_make_progress(uint64_t target, uint64_t *present);
bool ff_tf_init_progress(uint64_t target, uint64_t field, uint64_t value);
bool ff_tf_buffer_log(uint64_t ctx, uint64_t late);
bool ff_tf_parent(uint64_t thread, uint64_t *parent);
bool ff_tf_async_sync(uint64_t parent, uint64_t *mutex, uint64_t *cond);
bool ff_tf_async_busy(uint64_t parent, uint64_t *busy);
bool ff_tf_async_state(uint64_t parent, uint64_t held);
bool ff_tf_check_async(uint64_t parent);
bool ff_tf_hardware(uint64_t ctx, uint64_t *present, uint64_t *threadsafe, uint64_t *asyncsafe);
bool ff_tf_set_threadsafe(uint64_t thread, uint64_t safe);
bool ff_tf_serializing(uint64_t thread, uint64_t *busy);
bool ff_tf_hw_mutex(uint64_t parent, uint64_t *mutex);
bool ff_tf_set_serializing(uint64_t thread);
bool ff_tf_set_async(uint64_t thread);
bool ff_tf_check_stash(uint64_t parent);
bool ff_tf_stash(uint64_t ctx, uint64_t parent);
bool ff_tf_finished(uint64_t thread, uint64_t *finished);
bool ff_tf_warn_finished(uint64_t ctx);
bool ff_tf_setup_finished(uint64_t thread);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_thread_frame_transfer(uint64_t target, uint64_t source, uint64_t replace, uint64_t *status);
bool vive_thread_frame_release(uint64_t target, uint64_t threaded);
bool vive_thread_frame_direct(uint64_t ctx, uint64_t target, uint64_t flags, uint64_t extended, uint64_t *status);
bool vive_thread_frame_startable(uint64_t ctx, uint64_t *allowed);
bool vive_thread_frame_get(uint64_t ctx, uint64_t frame, uint64_t flags, uint64_t *status);
bool vive_thread_frame_get_ext(uint64_t ctx, uint64_t target, uint64_t flags, uint64_t oom, uint64_t *status);
bool vive_thread_frame_progress(uint64_t target, uint64_t n, uint64_t field, uint64_t waiting);
bool vive_thread_frame_async(uint64_t parent, uint64_t acquire);
bool vive_thread_frame_finish(uint64_t ctx);
#endif
#endif
