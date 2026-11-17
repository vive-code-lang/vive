/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MJPEG_SOS_H
#define VIVE_FFMPEG_MJPEG_SOS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_sos_advance(uint64_t, uint64_t);
bool ff_vive_sos_report(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sos_count(uint64_t, uint64_t);
bool ff_vive_sos_bind(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sos_spectral(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sos_grid(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sos_prepare(uint64_t);
bool ff_vive_sos_hardware(uint64_t, uint64_t *);
bool ff_vive_sos_jpegls(uint64_t, uint64_t *);
bool ff_vive_sos_packed(uint64_t, uint64_t *);
bool ff_vive_sos_planar(uint64_t, uint64_t *);
bool ff_vive_sos_ac(uint64_t, uint64_t *);
bool ff_vive_sos_dc(uint64_t, uint64_t *);
bool ff_vive_sos_commit_unescaped(uint64_t);

bool vive_mjpeg_sos_raw_extent(const uint8_t *, size_t, uint64_t *);
bool vive_mjpeg_sos_read(const uint8_t *, size_t, const uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
