/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Additive copy of iteration-local-owners/actor.h at 112518708ac64f2e81d1721285791b66cdfad5ce. */
#ifndef VIVE_ITERATION_TRANSITION_FAULT_ACTOR_H
#define VIVE_ITERATION_TRANSITION_FAULT_ACTOR_H
#include <stdbool.h>
#include <stdint.h>
bool il_open(uint64_t index, uint64_t *handle, uint64_t *data);
bool il_read(uint64_t handle, uint64_t *data);
bool il_close(uint64_t handle, uint64_t *data);
void il_begin(uint64_t open_error_at, uint64_t read_error_at, uint64_t close_error_at);
void il_fault(uint64_t kind);
void il_report(void);
bool il_end(void);
#endif
