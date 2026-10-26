/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_RECODE_TRANSFER_AUDIT_H
#define VIVE_RECODE_TRANSFER_AUDIT_H
#include <stdbool.h>
#include <stdint.h>
#ifdef NDEBUG
#error "The transfer witness requires its runtime assertions"
#endif

bool vive_sequential(uint64_t mode, uint64_t *result);
bool vive_producer(uint64_t mode, uint64_t *sent);
bool vive_consumer(uint64_t mode, uint64_t *received);

void audit_reset(unsigned denied);
unsigned audit_finished(void);
uint64_t audit_id(unsigned index);
unsigned audit_cross_thread(void);
#endif
