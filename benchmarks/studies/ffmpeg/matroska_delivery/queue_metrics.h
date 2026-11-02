/* Include after the registered Matroska queue definitions in the observation build. */
#include "queue_observation.h"

struct QueueMetrics mkv_queue_metrics;

static int observed_put(PacketList *q, AVPacket *p)
{
    int status = matroska_queue_put(q, p);
    if (status >= 0) {
        ++mkv_queue_metrics.pushes;
        ++mkv_queue_metrics.depth;
        if (mkv_queue_metrics.depth > mkv_queue_metrics.peak)
            mkv_queue_metrics.peak = mkv_queue_metrics.depth;
    }
    return status;
}

static int observed_pop(PacketList *q, AVPacket *p)
{
    int found = matroska_queue_pop(q, p);
    if (found) {
        ++mkv_queue_metrics.pops;
        --mkv_queue_metrics.depth;
    } else {
        ++mkv_queue_metrics.empty_polls;
    }
    return found;
}

static void observed_free(PacketList *q)
{
    mkv_queue_metrics.cleared += mkv_queue_metrics.depth;
    mkv_queue_metrics.depth = 0;
    matroska_queue_free(q);
}

#undef matroska_queue_put
#undef matroska_queue_pop
#undef matroska_queue_free
#define matroska_queue_put observed_put
#define matroska_queue_pop observed_pop
#define matroska_queue_free observed_free
