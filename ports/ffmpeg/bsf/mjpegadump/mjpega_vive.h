/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MJPEGA_H
#define VIVE_MJPEGA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_mja_receive(uint64_t job, uint64_t *raw, uint64_t *length, uint64_t *status);
bool ff_vive_mja_allocate(uint64_t job, uint64_t size, uint64_t *raw);
bool ff_vive_mja_properties(uint64_t job);
bool ff_vive_mja_plan(uint64_t job, uint64_t *action, uint64_t *quant, uint64_t *huff,
                      uint64_t *frame, uint64_t *scan, uint64_t *data);
bool ff_vive_mja_render(uint64_t job, uint64_t quant, uint64_t huff, uint64_t frame,
                        uint64_t scan, uint64_t data);
bool ff_vive_mja_free_input(uint64_t raw);
bool ff_vive_mja_unref_output(uint64_t raw);
bool ff_vive_mja_move_input(uint64_t raw);
bool ff_vive_mja_notice(uint64_t raw, uint64_t existing);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mjpega_filter(uint64_t job, uint64_t *status);
bool vive_mjpega_plan(const uint8_t *input, size_t n, uint64_t *action, uint64_t *quant,
                      uint64_t *huff, uint64_t *frame, uint64_t *scan, uint64_t *data);
bool vive_mjpega_write(const uint8_t *input, size_t n, uint8_t *output, size_t cap,
                       uint64_t quant, uint64_t huff, uint64_t frame, uint64_t scan, uint64_t data);
#endif
#endif
