/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_PHASE_ITERATION_ACTOR_H
#define VIVE_PHASE_ITERATION_ACTOR_H
#include <stdbool.h>
#include <stdint.h>
bool wp_open(uint64_t, uint64_t *, uint64_t *);
bool wp_queue(uint64_t, uint64_t, uint64_t, uint64_t *);
bool wp_flush_outcome(uint64_t, uint64_t *, uint64_t *);
bool wp_close(uint64_t, uint64_t *);
bool wp_discard(uint64_t, uint64_t *);
bool wp_release_unknown(uint64_t, uint64_t *);
void wp_begin(unsigned);
void wp_report(void);
bool wp_end(void);
#endif
