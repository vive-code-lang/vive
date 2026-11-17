/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DELAY_MODULATION_H
#define VIVE_FFMPEG_DELAY_MODULATION_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct AVFilterLink;
struct AVFrame;
typedef struct ViveDelayFrameOps {
    bool (*render)(struct AVFilterLink *, struct AVFrame *, struct AVFrame *, unsigned,
                   uint64_t, uint64_t, uint64_t *, uint64_t *);
    void (*commit)(struct AVFilterLink *, struct AVFrame *, uint64_t, uint64_t);
} ViveDelayFrameOps;

int ff_vive_delay_frame(struct AVFilterLink *, struct AVFrame *, unsigned, uint64_t, uint64_t,
                        const ViveDelayFrameOps *);

bool vde_allocate_frame(uint64_t, uint64_t, uint64_t *);
bool vde_chorus_decode(uint64_t, uint64_t, uint64_t *);
bool vde_chorus_push(uint64_t, uint64_t, uint64_t *);
bool vde_chorus_request(uint64_t, uint64_t *);
bool vde_chorus_reserve(uint64_t, uint64_t);
bool vde_chorus_ring(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vde_chorus_scan(uint64_t, uint64_t, uint64_t *);
bool vde_chorus_stamp(uint64_t, uint64_t, uint64_t, uint64_t);
bool vde_chorus_tail(uint64_t, uint64_t, uint64_t *);
bool vde_chorus_taps(uint64_t, uint64_t);
bool vde_chorus_warn(uint64_t);
bool vde_chorus_wave(uint64_t, uint64_t, uint64_t);
bool vde_chorus_waves(uint64_t, uint64_t);
bool vde_commit(uint64_t, uint64_t, uint64_t);
bool vde_flanger_allocate(uint64_t, uint64_t, uint64_t, uint64_t);
bool vde_flanger_ring(uint64_t, uint64_t *);
bool vde_flanger_wave(uint64_t, uint64_t, uint64_t, uint64_t);
bool vde_free_frame(uint64_t);
bool vde_phaser_allocate(uint64_t, uint64_t, uint64_t, uint64_t);
bool vde_phaser_wave(uint64_t, uint64_t, uint64_t, uint64_t);
bool vde_render_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
                      uint64_t *);
bool vde_send_frame(uint64_t, uint64_t, uint64_t *);

bool vive_chorus_counts(uint64_t, uint64_t, uint64_t *);
bool vive_chorus_drain(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_chorus_parse(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_chorus_pts(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_chorus_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                     const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t *);
bool vive_chorus_setup(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                       const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_chorus_space(const uint8_t *, size_t, uint64_t *);
bool vive_delay_effect_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t *);
bool vive_flanger_gains(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_flanger_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, const uint8_t *,
                      size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_flanger_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *);
bool vive_phaser_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, const uint8_t *,
                     size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t *, uint64_t *);
bool vive_phaser_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_phaser_warnings(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
