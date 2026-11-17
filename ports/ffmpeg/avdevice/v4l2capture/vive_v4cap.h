/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_V4CAP_H
#define VIVE_V4CAP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vc_attach(uint64_t, uint64_t, uint64_t *);
bool ff_vc_cancel(uint64_t);
bool ff_vc_claim(uint64_t, uint64_t *);
bool ff_vc_copy(uint64_t, uint64_t, uint64_t *);
bool ff_vc_dequeue(uint64_t, uint64_t *);
bool ff_vc_discard(uint64_t);
bool ff_vc_frame(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vc_learn(uint64_t, uint64_t);
bool ff_vc_lend(uint64_t, uint64_t, uint64_t *);
bool ff_vc_map(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vc_query(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vc_queue(uint64_t, uint64_t, uint64_t *);
bool ff_vc_release_pool(uint64_t);
bool ff_vc_request(uint64_t, uint64_t *, uint64_t *);
bool ff_vc_requeue(uint64_t, uint64_t *);
bool ff_vc_stamp(uint64_t);
bool ff_vc_stream_off(uint64_t);
bool ff_vc_stream_on(uint64_t, uint64_t *);
bool vive_v4cap_close(uint64_t x0);
bool vive_v4cap_map(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_v4cap_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_v4cap_should_copy(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_v4cap_start(uint64_t x0, uint64_t x1, uint64_t *result);
#endif
