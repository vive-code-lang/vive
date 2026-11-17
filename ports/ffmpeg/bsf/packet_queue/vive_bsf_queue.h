/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_BSF_QUEUE_H
#define VIVE_BSF_QUEUE_H
#include <stdbool.h>
#include <stdint.h>

bool vive_bsf_queue_ready(uint64_t, uint64_t, uint64_t *);
bool vive_bsf_queue_send(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_bsf_queue_receive(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_bsf_seal(uint64_t);
bool ff_vive_bsf_after_eof(uint64_t);
bool ff_vive_bsf_refcount_input(uint64_t);
bool ff_vive_bsf_store(uint64_t);
bool ff_vive_bsf_new_shell(uint64_t);
bool ff_vive_bsf_exchange(uint64_t);
bool ff_vive_bsf_take_ref(uint64_t);
#endif
