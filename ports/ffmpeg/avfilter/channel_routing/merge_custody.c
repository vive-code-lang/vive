/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "merge.h"
#include <assert.h>

/* Fail each consuming boundary after an earlier input has been acquired. */
typedef struct Batch {
    char fault;
    unsigned held, taken, released, stopped;
    bool allocated, dropped, sent;
} Batch;

static Batch *batch(uint64_t job) { return (Batch *)(uintptr_t)job; }
static bool refuse(uint64_t *why) { *why = (uint64_t)(int64_t)-78; return false; }

bool vma_downstream(uint64_t job, uint64_t *status)
{
    *status = batch(job)->fault == 'B' ? (uint64_t)(int64_t)-29 : 0;
    return true;
}
bool vma_stop(uint64_t job, uint64_t i, uint64_t status)
{
    assert((int64_t)status == -29 && i == batch(job)->stopped);
    batch(job)->stopped++;
    return true;
}
bool vma_queued(uint64_t job, uint64_t i, uint64_t *samples) { *samples = 7 - i; return true; }

bool vma_consume(uint64_t job, uint64_t i, uint64_t samples, uint64_t *why)
{
    Batch *b = batch(job);
    assert(samples == 5 && i == b->taken);
    if (b->fault == 'C' && i == 1)
        return refuse(why);
    b->taken++;
    b->held |= 1u << i;
    return true;
}
bool vma_allocate_frame(uint64_t job, uint64_t samples, uint64_t clock, uint64_t *raw, uint64_t *why)
{
    assert(samples == 5 && clock == 0 && batch(job)->held == 7);
    if (batch(job)->fault == 'A')
        return refuse(why);
    *raw = job;
    batch(job)->allocated = true;
    return true;
}
bool vma_frame_layout(uint64_t job, uint64_t raw, uint64_t *why)
{
    assert(raw == job && batch(job)->allocated);
    return batch(job)->fault == 'L' ? refuse(why) : true;
}
bool vma_copy_input(uint64_t job, uint64_t raw, uint64_t i, uint64_t offset, uint64_t *width, uint64_t *why)
{
    assert(raw == job && offset == i * 2 && batch(job)->held == 7);
    *width = 2;
    return batch(job)->fault == 'D' && i == 1 ? refuse(why) : true;
}
bool vma_release_input(uint64_t job, uint64_t i)
{
    Batch *b = batch(job);
    assert(i == b->released && (b->held & (1u << i)));
    b->released++;
    b->held ^= 1u << i;
    return true;
}
bool vma_release_output(uint64_t raw)
{
    Batch *b = batch(raw);
    assert(!b->held && b->allocated && !b->dropped);
    b->dropped = true;
    return true;
}
bool vma_send_output(uint64_t job, uint64_t raw, uint64_t *why)
{
    assert(raw == job && !batch(job)->held && !batch(job)->dropped);
    batch(job)->sent = true;
    *why = (uint64_t)(int64_t)-27;
    return true;
}
bool vma_acknowledge(uint64_t job, uint64_t i, uint64_t *status, uint64_t *pts) { return false; }
bool vma_publish(uint64_t job, uint64_t status, uint64_t pts) { return false; }
bool vma_wanted(uint64_t job) { return false; }
bool vma_request(uint64_t job, uint64_t i) { return false; }

int main(void)
{
    const char *faults = "BCALDF";
    for (const char *f = faults; *f; f++) {
        Batch b = { .fault = *f };
        uint64_t status;
        assert(vive_amerge_activate((uintptr_t)&b, 3, &status));
        assert(!b.held && b.taken == b.released);
        assert(b.stopped == (*f == 'B' ? 3 : 0));
        assert(b.taken == (*f == 'B' ? 0 : *f == 'C' ? 1 : 3));
        assert(b.dropped == (*f == 'L' || *f == 'D'));
        assert(b.sent == (*f == 'F'));
        assert((int64_t)status == (*f == 'B' ? 0 : *f == 'F' ? -27 : -78));
    }
}
