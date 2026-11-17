/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PROGRESSFRAME_H
#define VIVE_FFMPEG_PROGRESSFRAME_H
#include <stdint.h>
#include <stdbool.h>

#include "progress_atomic_api.h"

bool ff_vp_initialize(uint64_t progress, uint64_t value);
bool ff_vp_mode(uint64_t progress, uint64_t *mode);
bool ff_vp_save_mode(uint64_t progress, uint64_t mode);
bool ff_vp_init_sync(uint64_t progress, uint64_t *rc);
bool ff_vp_destroy_sync(uint64_t progress);
bool ff_pf_check_empty(uint64_t frame);
bool ff_pf_consistent(uint64_t frame);
bool ff_pf_check_live(uint64_t frame);
bool ff_pf_acquire(uint64_t ctx, uint64_t frame, uint64_t *owner);
bool ff_pf_image(uint64_t owner, uint64_t *native);
bool ff_pf_frame_image(uint64_t frame, uint64_t *native);
bool ff_pf_install(uint64_t frame, uint64_t native);
bool ff_pf_retain(uint64_t dst, uint64_t src);
bool ff_pf_release(uint64_t frame);
bool ff_pf_request_buffer(uint64_t ctx, uint64_t native, uint64_t flags, uint64_t *rc);
bool ff_pf_threaded(uint64_t ctx, uint64_t *mode);
bool ff_pf_begin(uint64_t owner, uint64_t mode, uint64_t *rc);
bool ff_pf_reset(uint64_t owner);
bool ff_pf_destroy(uint64_t owner);
bool ff_pf_new_image(uint64_t owner, uint64_t *present);
bool ff_pf_reset_image(uint64_t owner);
bool ff_pf_free_image(uint64_t owner);
bool ff_pf_uses_pool(uint64_t ctx, uint64_t *yes);
bool ff_pf_create_pool(uint64_t ctx, uint64_t *present);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_pooled_progress_step(uint64_t address, uint64_t n, uint64_t waiting, uint64_t mutex, uint64_t cond);
bool vive_pooled_progress_init(uint64_t progress, uint64_t mode, uint64_t native_threads, uint64_t *status);
bool vive_pooled_progress_destroy(uint64_t progress, uint64_t native_threads);
bool vive_pooled_progress_reset(uint64_t progress);
bool vive_pooled_picture_alloc(uint64_t ctx, uint64_t frame, uint64_t oom, uint64_t *status);
bool vive_pooled_picture_buffer(uint64_t ctx, uint64_t frame, uint64_t flags, uint64_t oom, uint64_t *status);
bool vive_pooled_picture_ref(uint64_t dst, uint64_t src);
bool vive_pooled_picture_unref(uint64_t frame);
bool vive_pooled_picture_replace(uint64_t dst, uint64_t src);
bool vive_pooled_picture_start(uint64_t ctx, uint64_t owner, uint64_t oom, uint64_t *status);
bool vive_pooled_picture_finish(uint64_t owner, uint64_t destroy);
bool vive_pooled_pictures_open(uint64_t ctx, uint64_t oom, uint64_t *status);
#endif
#endif
