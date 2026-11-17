/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MJPEG_SMV_H
#define VIVE_FFMPEG_MJPEG_SMV_H
#include <stdbool.h>
#include <stdint.h>
bool ff_vive_smv_acquire(uint64_t, uint64_t *);
bool ff_vive_smv_clear_saved(uint64_t);
bool ff_vive_smv_decode(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_smv_release_packet(uint64_t);
bool ff_vive_smv_timing(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_smv_set_duration(uint64_t, uint64_t);
bool ff_vive_smv_reference(uint64_t, uint64_t *);
bool ff_vive_smv_rows(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_smv_present(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool vive_mjpeg_smv_crop(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mjpeg_smv_receive(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
