/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AHISTOGRAM_H
#define VIVE_FFMPEG_AHISTOGRAM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "picture_flow_api.h"
VIVE_PICTURE_FLOW_API(ahistogram);

bool vive_ahist_paint(const uint8_t *add, size_t add_size, const uint8_t *sub, size_t sub_size,
                      uint8_t *summary, size_t summary_size, uint8_t *yp, size_t yp_size, uint8_t *up,
                      size_t up_size, uint8_t *vp, size_t vp_size, uint8_t *ap, size_t ap_size, uint64_t ys,
                      uint64_t us, uint64_t vs, uint64_t as_, uint64_t width, uint64_t height, uint64_t top,
                      uint64_t pos, uint64_t chans, uint64_t separate, uint64_t mode, uint64_t slide,
                      uint64_t fresh, uint64_t largest, uint64_t *next);
bool vive_ahist_input(uint64_t ctx, uint64_t width, uint64_t channels, uint64_t separate, uint64_t rate,
                      uint64_t num, uint64_t den, uint64_t oom, uint64_t *code);
bool vive_ahist_output(uint64_t ctx, uint64_t width, uint64_t height, uint64_t ratio, uint64_t separate,
                       uint64_t oom, uint64_t *code);
bool vive_ahist_frame(uint64_t ctx, uint64_t raw, uint64_t samples, uint64_t channels, uint64_t width,
                      uint64_t separate, uint64_t history, uint64_t slot, uint64_t oom, uint64_t *code);
bool vive_ahist_uninit(uint64_t ctx, uint64_t capacity);
bool vive_ahist_add(const uint8_t *src, size_t src_size, uint8_t *counts, size_t counts_size, uint64_t base,
                    uint64_t width, uint64_t logarithmic, uint64_t signed_mode, uint64_t big);
bool vive_ahist_max(const uint8_t *added, size_t added_size, const uint8_t *removed, size_t removed_size,
                    uint64_t *peak);

bool vhist_allocate_bins(uint64_t, uint64_t, uint64_t);
bool vhist_allocate_picture(uint64_t);
bool vhist_allocate_summary(uint64_t, uint64_t);
bool vhist_clone(uint64_t, uint64_t *);
bool vhist_free_slot(uint64_t, uint64_t);
bool vhist_free_storage(uint64_t);
bool vhist_input_shape(uint64_t, uint64_t, uint64_t);
bool vhist_keep(uint64_t, uint64_t, uint64_t, uint64_t);
bool vhist_lookup(uint64_t, uint64_t, uint64_t *);
bool vhist_matches(uint64_t, uint64_t *);
bool vhist_paint(uint64_t, uint64_t);
bool vhist_picture_shape(uint64_t, uint64_t);
bool vhist_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vhist_release(uint64_t);
bool vhist_stamp(uint64_t, uint64_t);
bool vhist_submit(uint64_t, uint64_t, uint64_t *);
bool vhist_writable(uint64_t, uint64_t *);
#endif
