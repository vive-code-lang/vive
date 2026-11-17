/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CODEC_QUEUE_H
#define VIVE_FFMPEG_CODEC_QUEUE_H
#include <stddef.h>

struct FFTask;
typedef struct ViveCodecQueue {
    void *user_data;
    int local_context_size;
    int priorities;
    size_t bucket_size;
    int (*run)(struct FFTask *, void *, void *);
    void (*push)(void *, int, struct FFTask *);
    struct FFTask *(*take)(void *, int);
} ViveCodecQueue;

/* Private libavutil ABI for a codec with its own checked queue discipline. */
void *avpriv_vive_executor_alloc(const ViveCodecQueue *queue, int threads);
void avpriv_vive_executor_execute(void *executor, void *task);
void avpriv_vive_executor_free(void *slot);
#endif
