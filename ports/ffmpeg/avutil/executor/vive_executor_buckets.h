/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VIVE_EXECUTOR_BUCKETS_H
#define VIVE_FFMPEG_VIVE_EXECUTOR_BUCKETS_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vex_priority(uint64_t node, uint64_t *rank);
bool ff_vex_first(uint64_t queues, uint64_t bucket, uint64_t *node);
bool ff_vex_last(uint64_t queues, uint64_t bucket, uint64_t *node);
bool ff_vex_set_first(uint64_t queues, uint64_t bucket, uint64_t node);
bool ff_vex_set_last(uint64_t queues, uint64_t bucket, uint64_t node);
bool ff_vex_next(uint64_t node, uint64_t *successor);
bool ff_vex_connect(uint64_t node, uint64_t successor);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avexec_bucket_push(uint64_t queues, uint64_t count, uint64_t task);
bool vive_avexec_bucket_take(uint64_t queues, uint64_t count, uint64_t *result);
#endif
#endif
