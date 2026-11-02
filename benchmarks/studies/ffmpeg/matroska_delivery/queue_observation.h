struct QueueMetrics {
    unsigned pushes, pops, empty_polls, cleared, depth, peak;
};
extern struct QueueMetrics mkv_queue_metrics;
