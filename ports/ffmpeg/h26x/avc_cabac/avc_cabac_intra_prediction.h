/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CABAC_INTRA_PREDICTION_H
#define VIVE_AVC_CABAC_INTRA_PREDICTION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_avci_cursor(uint64_t job, uint64_t pos, uint64_t low, uint64_t range);
bool ff_vive_avci_trace_predict(uint64_t job, uint64_t a, uint64_t b, uint64_t minimum);
bool ff_vive_avci_trace_mode(uint64_t job, uint64_t predicted, uint64_t actual);
bool ff_vive_avci_neighbours(uint64_t job, uint64_t *left, uint64_t *top);
bool ff_vive_avci_raw(uint64_t job, uint64_t mode);
bool ff_vive_avci_chroma(uint64_t job, uint64_t mode);
bool ff_vive_avci_luma16(uint64_t job, uint64_t mode, uint64_t valid);
bool ff_vive_avci_report(uint64_t job, uint64_t small, uint64_t fault);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_cabac_intra_prediction(const uint8_t *src, size_t bytes,
                                     uint8_t *states, size_t states_size,
                                     uint8_t *cache, size_t cache_size,
                                     uint8_t *history, size_t history_size,
                                     uint64_t job, uint64_t low, uint64_t range, uint64_t end,
                                     uint64_t unchecked, uint64_t kind, uint64_t allowed,
                                     uint64_t chroma, uint64_t top, uint64_t left,
                                     uint64_t neighbor, uint64_t mode16, uint64_t trace,
                                     uint64_t *out_kind, uint64_t *refused);
#endif
#endif
