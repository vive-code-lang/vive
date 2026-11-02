// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <stdint.h>
#include <stdbool.h>
typedef struct {
    uint64_t regular, bits, interrupted, context_sum, limit;
    bool interrupt_runs;
} SampleJob;
#ifdef __cplusplus
extern "C" {
#endif
bool ff_vive_jls_bits(uint64_t job, uint64_t width, uint64_t *value);
bool ff_vive_jls_regular(uint64_t job, uint64_t context, uint64_t *bias, uint64_t *error);
bool ff_vive_jls_interrupt(uint64_t job, uint64_t exponent, uint64_t *error);
#ifdef __cplusplus
}
#endif
