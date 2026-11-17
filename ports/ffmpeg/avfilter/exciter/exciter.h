/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_EXCITER_H
#define VIVE_FFMPEG_EXCITER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vex_state(uint64_t, uint64_t, uint64_t);
bool vex_coefficients(uint64_t);
bool vex_option(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vex_output(uint64_t, uint64_t, uint64_t *);
bool vex_render(uint64_t, uint64_t, uint64_t);
bool vex_free(uint64_t);
bool vex_send(uint64_t, uint64_t, uint64_t *);

bool vive_exciter_coefficients(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_exciter_samples(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t);
bool vive_exciter_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_exciter_command(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_exciter_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
