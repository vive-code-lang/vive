/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ASTATS_H
#define VIVE_FFMPEG_ASTATS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vst_llrint(uint64_t, uint64_t *);
bool vst_reset_channel(uint64_t, uint64_t);
bool vst_execute(uint64_t, uint64_t);
bool vst_progress(uint64_t, uint64_t, uint64_t);
bool vst_metadata(uint64_t);
bool vst_visit_channel(uint64_t, uint64_t);
bool vst_release(uint64_t);
bool vst_send(uint64_t, uint64_t, uint64_t *);

bool vive_astats_config(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_astats_reset(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_astats_reset_graph(uint64_t, uint64_t);
bool vive_astats_samples(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint8_t *, size_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_astats_slice(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_astats_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_astats_report(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
