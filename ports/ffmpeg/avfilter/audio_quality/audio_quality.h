/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AUDIO_QUALITY_H
#define VIVE_AUDIO_QUALITY_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_quality_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_quality_activate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_quality_close(uint64_t, uint64_t);
bool vive_quality_slice(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_quality_accumulate(const uint8_t *input, size_t input_bytes, const uint8_t *reference,
                             size_t reference_bytes, uint8_t *stats, size_t stats_bytes,
                             uint64_t width, uint64_t mode, uint64_t big);
bool vive_quality_metric(const uint8_t *stats, size_t stats_bytes, uint64_t mode, uint64_t maximum,
                         uint64_t samples, uint64_t big, uint64_t *result);

bool vqa_downstream(uint64_t, uint64_t *);
bool vqa_stop(uint64_t, uint64_t, uint64_t);
bool vqa_state(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vqa_ack(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vqa_publish(uint64_t, uint64_t, uint64_t);
bool vqa_wanted(uint64_t, uint64_t *);
bool vqa_request(uint64_t, uint64_t);
bool vqa_consume(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vqa_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vqa_execute(uint64_t, uint64_t);
bool vqa_channel(uint64_t, uint64_t);
bool vqa_release(uint64_t, uint64_t);
bool vqa_forward(uint64_t, uint64_t, uint64_t *);
bool vqa_allocate(uint64_t, uint64_t);
bool vqa_report(uint64_t, uint64_t);
bool vqa_free_stats(uint64_t);
#endif
