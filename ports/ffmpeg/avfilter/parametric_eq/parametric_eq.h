/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PARAMETRIC_EQ_H
#define VIVE_FFMPEG_PARAMETRIC_EQ_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_eq_edit(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                  uint64_t, uint64_t, uint64_t);
bool vive_eq_band_samples(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_eq_configure(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_eq_command(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_eq_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_eq_slice(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_eq_curve(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                   uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool vpeq_number(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vpeq_install(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vpeq_change(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vpeq_redraw(uint64_t, uint64_t *);
bool vpeq_color(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vpeq_band(uint64_t, uint64_t, uint64_t);
bool vpeq_schedule(uint64_t, uint64_t);
bool vpeq_audio(uint64_t, uint64_t, uint64_t *);
bool vpeq_image(uint64_t, uint64_t, uint64_t *);
bool vpeq_discard(uint64_t);
#endif
