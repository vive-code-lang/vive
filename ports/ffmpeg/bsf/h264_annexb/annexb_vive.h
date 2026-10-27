/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H264_ANNEXB_H
#define VIVE_H264_ANNEXB_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_annexb_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_annexb_config_drop(uint64_t);
bool ff_vive_annexb_config_parse(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_annexb_config_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_annexb_config_set(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_annexb_forward(uint64_t);
bool ff_vive_annexb_free(uint64_t);
bool ff_vive_annexb_grow(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_annexb_measure(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_annexb_prepare(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_annexb_props(uint64_t, uint64_t *);
bool ff_vive_annexb_receive(uint64_t, uint64_t *);
bool ff_vive_annexb_release_set(uint64_t, uint64_t);
bool ff_vive_annexb_render(uint64_t, uint64_t *);
bool ff_vive_annexb_save(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_annexb_unref(uint64_t);
bool ff_vive_annexb_warn(uint64_t, uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_annexb_plan(const uint8_t *src, size_t size, uint64_t width, uint64_t job, uint64_t state,
                      uint64_t sps, uint64_t pps, uint64_t *changed, uint64_t *total);
bool vive_annexb_close(uint64_t ctx, uint64_t *done);
bool vive_annexb_config(const uint8_t *src, size_t size, uint64_t job,
                        uint64_t *width, uint64_t *split, uint64_t *total, uint64_t *status);
bool vive_annexb_config_unit(const uint8_t *src, size_t size, uint8_t *dst, size_t capacity, uint64_t *used);
bool vive_annexb_existing(const uint8_t *src, size_t size, uint64_t *annexb);
bool vive_annexb_filter(uint64_t job, uint64_t *status);
bool vive_annexb_install(uint64_t job, uint64_t *status);
bool vive_annexb_reset(uint64_t parsed, uint64_t *state);
bool vive_annexb_walk(const uint8_t *src, size_t size, const uint8_t *sps, size_t sps_size,
                      const uint8_t *pps, size_t pps_size, uint8_t *dst, size_t capacity,
                      uint64_t width, uint64_t initial, uint64_t emit, uint64_t job,
                      uint64_t *written, uint64_t *final);
#endif
#endif
