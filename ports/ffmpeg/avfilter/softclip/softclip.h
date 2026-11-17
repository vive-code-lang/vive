/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SOFTCLIP_H
#define VIVE_FFMPEG_SOFTCLIP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sc_config(uint64_t ctx, uint8_t *coeff, size_t coeff_size, uint64_t rate, uint64_t channels,
                    uint64_t oom, uint64_t *code);
bool vive_sc_free(uint64_t ctx);
bool vive_sc_plane(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size, const uint8_t *coeff,
                   size_t coeff_size, uint8_t *history, size_t history_size, uint64_t os, uint64_t kind,
                   uint64_t threshold, uint64_t output, uint64_t param, uint64_t width, uint64_t big);
bool vive_sc_frame(uint64_t job, uint64_t input, uint64_t samples, uint64_t channels, uint64_t os,
                   uint64_t writable, uint64_t threads, uint64_t oom, uint64_t *status);
bool vive_sc_slice(uint64_t job, uint64_t channels, uint64_t index, uint64_t workers);

bool vsc_channel(uint64_t, uint64_t);
bool vsc_free(uint64_t);
bool vsc_output(uint64_t, uint64_t, uint64_t *);
bool vsc_release_state(uint64_t);
bool vsc_render(uint64_t, uint64_t, uint64_t);
bool vsc_send(uint64_t, uint64_t, uint64_t *);
bool vsc_shape(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsc_state(uint64_t, uint64_t);
#endif
