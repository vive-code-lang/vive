/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_THREADMESSAGE_H
#define VIVE_THREADMESSAGE_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vmq_alloc(uint64_t *);
bool ff_vmq_release(uint64_t);
bool ff_vmq_owned(uint64_t, uint64_t *);
bool ff_vmq_publish(uint64_t, uint64_t);
bool ff_vmq_owner_free(uint64_t);
bool ff_vmq_init(uint64_t, uint64_t, uint64_t *);
bool ff_vmq_destroy(uint64_t, uint64_t);
bool ff_vmq_ring_init(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vmq_ring_free(uint64_t);
bool ff_vmq_lock(uint64_t);
bool ff_vmq_unlock(uint64_t);
bool ff_vmq_wait(uint64_t, uint64_t);
bool ff_vmq_signal(uint64_t, uint64_t, uint64_t);
bool ff_vmq_available(uint64_t, uint64_t, uint64_t *);
bool ff_vmq_error(uint64_t, uint64_t, uint64_t *);
bool ff_vmq_set_error(uint64_t, uint64_t, uint64_t);
bool ff_vmq_io(uint64_t, uint64_t, uint64_t);
bool ff_vmq_has_disposer(uint64_t, uint64_t *);
bool ff_vmq_consume(uint64_t, uint64_t);
bool ff_vmq_dispose(uint64_t, uint64_t);
bool vive_avmq_fits(uint64_t, uint64_t, uint64_t *);
bool vive_avmq_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avmq_transfer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avmq_count(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avmq_notify(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avmq_dispose(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avmq_flush(uint64_t, uint64_t);
bool vive_avmq_close(uint64_t, uint64_t);
#endif
