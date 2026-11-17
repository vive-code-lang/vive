/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DRMETER_H
#define VIVE_FFMPEG_DRMETER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vdr_inspect_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t);
bool vdr_send_frame(uint64_t, uint64_t, uint64_t *);
bool vdr_free_frame(uint64_t);
bool vdr_no_data(uint64_t);
bool vdr_print_channel(uint64_t, uint64_t, uint64_t);
bool vdr_print_overall(uint64_t, uint64_t);
bool vive_drmeter_config(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_drmeter_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t);
bool vive_drmeter_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t *);
bool vive_drmeter_report(uint64_t, uint8_t *, size_t, uint64_t, uint64_t);
#endif
