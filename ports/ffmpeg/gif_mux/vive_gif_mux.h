/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_GIF_MUX_H
#define VIVE_GIF_MUX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_gif_mux_loop(uint8_t *dst, size_t size, uint64_t repeats);
#endif
