#include "packet_job.h"

static bool grow(uint64_t raw, uint64_t at, uint64_t size, uint64_t extra, uint64_t *status) {
    FormatJob *job = (FormatJob *)(uintptr_t)raw;
    if (job->count == job->fail_at) {
        *status = (uint64_t)(int64_t)-12;  /* AVERROR(ENOMEM) */
        return false;
    }
    job->events[job->count++] = (FormatEvent){at, size, extra, 0};
    return true;
}
bool ff_vive_hevc_grow_packet(uint64_t job, uint64_t at, uint64_t size, uint64_t extra, uint64_t *status) {
    return grow(job, at, size, extra, status);
}
bool ff_vive_vvc_grow_packet(uint64_t job, uint64_t at, uint64_t size, uint64_t extra, uint64_t *status) {
    return grow(job, at, size, extra, status);
}
bool ff_vive_annexb_save(uint64_t raw, uint64_t kind, uint64_t first, uint64_t at, uint64_t size) {
    FormatJob *job = (FormatJob *)(uintptr_t)raw;
    if (job->count == job->fail_at) return false;
    job->events[job->count++] = (FormatEvent){at, size, first, kind};
    return true;
}
