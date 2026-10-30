/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AMR_BITS_H
#define VIVE_AMR_BITS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_amr_unpack(const uint8_t *, size_t, const uint8_t *, size_t,
                     uint8_t *, size_t, uint64_t, uint64_t);
bool vive_amrnb_pitch(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_amrnb_sparse_low(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_acelp_five_tracks(const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint8_t *, size_t, uint8_t *, size_t);
bool vive_amrnb_eight_pulses(const uint8_t *, size_t, uint64_t, uint8_t *, size_t,
                             uint8_t *, size_t);
bool vive_amrnb_gains(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t *, uint64_t *);
bool vive_amrwb_pitch(uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t *, uint64_t *, uint64_t *);
#endif
#endif
