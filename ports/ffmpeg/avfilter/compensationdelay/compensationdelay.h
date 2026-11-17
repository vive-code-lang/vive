/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_COMPENSATIONDELAY_H
#define VIVE_FFMPEG_COMPENSATIONDELAY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_compensation_samples(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_compensation_capacity(uint64_t, uint64_t *);
bool vive_compensation_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_compensation_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t *);

bool vcd_make_output(uint64_t, uint64_t, uint64_t *);
bool vcd_channel(uint64_t, uint64_t, uint64_t, uint64_t);
bool vcd_set_cursor(uint64_t, uint64_t);
bool vcd_free(uint64_t);
bool vcd_send(uint64_t, uint64_t, uint64_t *);
#endif
