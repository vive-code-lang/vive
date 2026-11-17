/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PSYCHOACOUSTIC_CLIP_H
#define VIVE_FFMPEG_PSYCHOACOUSTIC_CLIP_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_psy_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_psy_clip(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_psy_complex_to_real(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_psy_destroy(uint64_t, uint64_t);
bool vive_psy_finish(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_psy_limit(uint8_t *, size_t, const uint8_t *, size_t, uint64_t);
bool vive_psy_margins(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_psy_mask(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_psy_mask_shift(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_psy_peak(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_psy_prepare(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_psy_real_to_complex(uint8_t *, size_t, uint64_t);
bool vive_psy_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_psy_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_psy_spread(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_psy_window(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vpc_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vpc_allocate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vpc_clear(uint64_t, uint64_t);
bool vpc_clip(uint64_t, uint64_t, uint64_t);
bool vpc_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vpc_downstream(uint64_t, uint64_t *);
bool vpc_execute(uint64_t, uint64_t, uint64_t, uint64_t);
bool vpc_finish(uint64_t, uint64_t, uint64_t);
bool vpc_finish_plane(uint64_t, uint64_t);
bool vpc_free_plan(uint64_t, uint64_t);
bool vpc_free_storage(uint64_t);
bool vpc_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vpc_limit(uint64_t, uint64_t);
bool vpc_mask(uint64_t, uint64_t);
bool vpc_peak(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vpc_plan(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vpc_prepare(uint64_t, uint64_t);
bool vpc_queued(uint64_t, uint64_t *);
bool vpc_ready(uint64_t);
bool vpc_release(uint64_t);
bool vpc_request(uint64_t);
bool vpc_send(uint64_t, uint64_t, uint64_t *);
bool vpc_shift(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vpc_stop(uint64_t, uint64_t);
bool vpc_storage(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vpc_tables(uint64_t);
bool vpc_transform(uint64_t, uint64_t, uint64_t, uint64_t);
bool vpc_wanted(uint64_t, uint64_t *);
#endif
