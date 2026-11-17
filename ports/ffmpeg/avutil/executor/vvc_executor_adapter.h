/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_CODEC_EXEC_LOCAL
#include VIVE_CODEC_EXEC_LOCAL
#else
#include <vive_executor_buckets.h>
#endif

#include "libavutil/avassert.h"
#include <vive_codec_task_queue.h>

typedef struct ViveBucket { FFTask *head, *tail; } ViveBucket;
static FFTask *ve_node(uint64_t h) { return (FFTask *)(uintptr_t)h; }
static ViveBucket *ve_buckets(uint64_t h) { return (ViveBucket *)(uintptr_t)h; }

bool ff_vex_priority(uint64_t node, uint64_t *rank) { *rank = (uint32_t)ve_node(node)->priority; return true; }
bool ff_vex_first(uint64_t queues, uint64_t bucket, uint64_t *node)
{
    *node = (uintptr_t)ve_buckets(queues)[bucket].head;
    return true;
}
bool ff_vex_last(uint64_t queues, uint64_t bucket, uint64_t *node)
{
    *node = (uintptr_t)ve_buckets(queues)[bucket].tail;
    return true;
}
bool ff_vex_set_first(uint64_t queues, uint64_t bucket, uint64_t node)
{
    ve_buckets(queues)[bucket].head = ve_node(node);
    return true;
}
bool ff_vex_set_last(uint64_t queues, uint64_t bucket, uint64_t node)
{
    ve_buckets(queues)[bucket].tail = ve_node(node);
    return true;
}
bool ff_vex_next(uint64_t node, uint64_t *successor) { *successor = (uintptr_t)ve_node(node)->next; return true; }
bool ff_vex_connect(uint64_t node, uint64_t successor) { ve_node(node)->next = ve_node(successor); return true; }

static void ve_bucket_push(void *queues, int priorities, FFTask *task)
{
    av_assert0(vive_avexec_bucket_push((uintptr_t)queues, (uint32_t)priorities, (uintptr_t)task));
}
static FFTask *ve_bucket_take(void *queues, int priorities)
{
    uint64_t task;
    av_assert0(vive_avexec_bucket_take((uintptr_t)queues, (uint32_t)priorities, &task));
    return ve_node(task);
}
av_cold FFExecutor *ff_executor_alloc(const FFTaskCallbacks *cb, int count)
{
    if (!cb) return avpriv_vive_executor_alloc(NULL, count);
    const ViveCodecQueue queue = {
        .user_data = cb->user_data, .local_context_size = cb->local_context_size,
        .priorities = cb->priorities, .bucket_size = sizeof(ViveBucket), .run = cb->run,
        .push = ve_bucket_push, .take = ve_bucket_take,
    };
    return avpriv_vive_executor_alloc(&queue, count);
}
av_cold void ff_executor_free(FFExecutor **executor) { avpriv_vive_executor_free(executor); }
void ff_executor_execute(FFExecutor *executor, FFTask *task) { avpriv_vive_executor_execute(executor, task); }
