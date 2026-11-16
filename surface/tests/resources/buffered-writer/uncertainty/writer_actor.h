/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_UNCERTAIN_WRITER_ACTOR_H
#define VIVE_UNCERTAIN_WRITER_ACTOR_H
#include <stdbool.h>
#include <stdint.h>
bool bw_open(uint64_t *handle, uint64_t *data);
bool bw_queue(uint64_t handle, uint64_t a, uint64_t b, uint64_t *data);
bool bw_flush_outcome(uint64_t handle, uint64_t *tag, uint64_t *code);
bool bw_retry_known(uint64_t handle, uint64_t *data);
bool bw_resolve(uint64_t handle, uint64_t *data);
bool bw_close(uint64_t handle, uint64_t *data);
bool bw_discard(uint64_t handle, uint64_t *data);
bool bw_release_unknown(uint64_t handle, uint64_t *data);
void bw_actor_begin(unsigned scenario);
void bw_actor_report(void);
bool bw_actor_end(void);
#endif
