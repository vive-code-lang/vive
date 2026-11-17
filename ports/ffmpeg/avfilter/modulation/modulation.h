/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MODULATION_H
#define VIVE_FFMPEG_MODULATION_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct AVFilterContext;
struct AVFilterLink;
struct AVFrame;

typedef struct ViveModulation {
    const struct AVClass *class;
    double freq, depth;
    double *wave, **ring;
    size_t waves, frames, phase, cursor, channels;
} ViveModulation;

int ff_vmod_config(struct AVFilterLink *link, bool delay);
int ff_vmod_frame(struct AVFilterLink *link, struct AVFrame *input);
void ff_vmod_uninit(struct AVFilterContext *ctx);

bool vmod_allocate_tables(uint64_t, uint64_t, uint64_t, uint64_t);
bool vmod_fill_table(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vmod_allocate_frame(uint64_t, uint64_t, uint64_t *);
bool vmod_render_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vmod_commit(uint64_t, uint64_t, uint64_t);
bool vmod_free_frame(uint64_t);
bool vmod_send_frame(uint64_t, uint64_t, uint64_t *);

bool vive_modulation_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_modulation_wave(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_modulation_table(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_modulation_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_tremolo_row(const uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vibrato_row(const uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
