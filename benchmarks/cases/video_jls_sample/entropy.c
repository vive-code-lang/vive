// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "job.h"
static bool available(const SampleJob *job) {
    return job->regular+job->bits+job->interrupted<job->limit;
}
bool ff_vive_jls_bits(uint64_t address,uint64_t width,uint64_t *value) {
    SampleJob *job=(SampleJob *)(uintptr_t)address;
    if (!available(job)) return false;
    ++job->bits;
    *value=job->interrupt_runs ? 0 : (UINT64_C(1)<<width)-1;
    return true;
}
bool ff_vive_jls_regular(uint64_t address,uint64_t context,uint64_t *bias,uint64_t *error) {
    SampleJob *job=(SampleJob *)(uintptr_t)address;
    if (!available(job)) return false;
    ++job->regular;
    job->context_sum+=context;
    *bias=0; *error=0;
    return true;
}
bool ff_vive_jls_interrupt(uint64_t address,uint64_t exponent,uint64_t *error) {
    SampleJob *job=(SampleJob *)(uintptr_t)address;
    if (!available(job)) return false;
    ++job->interrupted;
    job->context_sum+=exponent;
    *error=0;
    return true;
}
