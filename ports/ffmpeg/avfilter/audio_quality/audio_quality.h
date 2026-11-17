/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AUDIO_QUALITY_H
#define VIVE_AUDIO_QUALITY_H
#include <stdbool.h>
#include <stdint.h>
#include "quality_metrics.h"

bool vive_quality_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_quality_activate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_quality_close(uint64_t, uint64_t);
bool vive_quality_slice(uint64_t, uint64_t, uint64_t, uint64_t);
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
