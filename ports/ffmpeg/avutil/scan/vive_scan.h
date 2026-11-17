/* SPDX-License-Identifier: MIT */
#ifndef VIVE_FFMPEG_SCAN_H
#define VIVE_FFMPEG_SCAN_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ff_av_scan(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_scan_space(uint64_t, uint64_t *);
bool vive_ff_scan_integer(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_ff_scan_float(const uint8_t *, size_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_scan_format_byte(uint64_t, uint64_t, uint64_t *);
bool ff_vive_scan_input_byte(uint64_t, uint64_t, uint64_t *);
bool ff_vive_scan_window(uint64_t, uint64_t, uint64_t *);
bool ff_vive_scan_argument(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_scan_put_byte(uint64_t, uint64_t, uint64_t);
bool ff_vive_scan_put_integer(uint64_t, uint64_t, uint64_t);
bool ff_vive_scan_put_pointer(uint64_t, uint64_t);
bool ff_vive_scan_put_float(uint64_t, uint64_t, uint64_t);
bool ff_vive_scan_tail_byte(uint64_t, uint64_t, uint64_t *);
bool ff_vive_scan_number(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_scan_errno(uint64_t);
bool ff_vive_scan_zero(uint64_t, uint64_t *);
bool ff_vive_scan_scalbn(uint64_t, uint64_t, uint64_t *);
bool ff_vive_scan_pow_limit(uint64_t *);
#endif
