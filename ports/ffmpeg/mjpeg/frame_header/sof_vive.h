/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MJPEG_SOF_H
#define VIVE_MJPEG_SOF_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_sof_reset(uint64_t job);
bool ff_vive_sof_length(uint64_t job, uint64_t *rc, uint64_t *size);
bool ff_vive_sof_cursor(uint64_t job, uint64_t after);
bool ff_vive_sof_profile(uint64_t job, uint64_t *raw, uint64_t *pegasus, uint64_t *lossless, uint64_t *progressive, uint64_t *ls, uint64_t *bayer, uint64_t *lowres);
bool ff_vive_sof_geometry(uint64_t job, uint64_t *w, uint64_t *h, uint64_t *depth, uint64_t *orig, uint64_t *first, uint64_t *multi, uint64_t *num, uint64_t *den);
bool ff_vive_sof_fields(uint64_t job, uint64_t *interlaced, uint64_t *bottom, uint64_t *polarity, uint64_t *got, uint64_t *n);
bool ff_vive_sof_stream(uint64_t job, uint64_t *smv, uint64_t *tag, uint64_t *frames, uint64_t *size);
bool ff_vive_sof_factor(uint64_t job, uint64_t i, uint64_t *h, uint64_t *v);
bool ff_vive_sof_color(uint64_t job, uint64_t *rgb, uint64_t *adobe, uint64_t *itu, uint64_t *force, uint64_t *palette);
bool ff_vive_sof_formats(uint64_t job, uint64_t *saved, uint64_t *palette, uint64_t *discard, uint64_t *hardware);
bool ff_vive_sof_rct(uint64_t job);
bool ff_vive_sof_precision(uint64_t job, uint64_t bits, uint64_t known);
bool ff_vive_sof_image_size(uint64_t job, uint64_t w, uint64_t h, uint64_t *rc);
bool ff_vive_sof_start_components(uint64_t job, uint64_t n);
bool ff_vive_sof_put_component(uint64_t job, uint64_t i, uint64_t id, uint64_t table, uint64_t hm, uint64_t vm, uint64_t at);
bool ff_vive_sof_note_component(uint64_t job, uint64_t i, uint64_t h, uint64_t v);
bool ff_vive_sof_cmyk(uint64_t job);
bool ff_vive_sof_resize(uint64_t job, uint64_t w, uint64_t h, uint64_t bits, uint64_t shape);
bool ff_vive_sof_new_field(uint64_t job, uint64_t bottom, uint64_t top);
bool ff_vive_sof_dimensions(uint64_t job, uint64_t w, uint64_t h, uint64_t *status);
bool ff_vive_sof_display_height(uint64_t job, uint64_t h);
bool ff_vive_sof_coded_height(uint64_t job, uint64_t *h);
bool ff_vive_sof_end_resize(uint64_t job);
bool ff_vive_sof_note_format(uint64_t job, uint64_t rgb, uint64_t shape);
bool ff_vive_sof_set_format(uint64_t job, uint64_t fmt, uint64_t range, uint64_t h, uint64_t v);
bool ff_vive_sof_descriptor(uint64_t job, uint64_t *present);
bool ff_vive_sof_negotiate(uint64_t job, uint64_t *state);
bool ff_vive_sof_use_format(uint64_t job);
bool ff_vive_sof_allocate_frame(uint64_t job, uint64_t *status);
bool ff_vive_sof_ready(uint64_t job);
bool ff_vive_sof_clear_palette(uint64_t job);
bool ff_vive_sof_note_frame(uint64_t job);
bool ff_vive_sof_frame_stride(uint64_t job, uint64_t i, uint64_t *stride);
bool ff_vive_sof_put_stride(uint64_t job, uint64_t i, uint64_t stride);
bool ff_vive_sof_allocate_blocks(uint64_t job, uint64_t i, uint64_t size, uint64_t stride, uint64_t *status);
bool ff_vive_sof_blank_bands(uint64_t job);
bool ff_vive_sof_hw_storage(uint64_t job, uint64_t *status);
bool ff_vive_sof_hw_start(uint64_t job, uint64_t *status);
bool ff_vive_sof_reject(uint64_t job, uint64_t reason, uint64_t x, uint64_t y, uint64_t z, uint64_t *status);

bool vive_mjpeg_sof_header(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_mjpeg_sof_clear_palette(uint8_t *, size_t);
#endif
