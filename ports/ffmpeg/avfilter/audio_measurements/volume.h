/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AUDIO_MEASUREMENTS_VOLUME_H
#define VIVE_AUDIO_MEASUREMENTS_VOLUME_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vmd_visit_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vmd_forward(uint64_t, uint64_t, uint64_t *);
bool vmd_release(uint64_t);
bool vmd_log10(uint64_t, uint64_t *);
bool vmd_samples(uint64_t, uint64_t);
bool vmd_volume(uint64_t, uint64_t, uint64_t);
bool vmd_bin(uint64_t, uint64_t, uint64_t);
bool vive_volumedetect_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_volumedetect_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_volumedetect_report(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
#endif
