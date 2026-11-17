/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PCTX_H
#define VIVE_PCTX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_pctx_api(uint64_t, uint64_t *);
bool ff_pctx_connect_query(uint64_t, uint64_t *);
bool ff_pctx_context(uint64_t, uint64_t *);
bool ff_pctx_count(uint64_t, uint64_t *);
bool ff_pctx_dial(uint64_t, uint64_t *);
bool ff_pctx_drop_context(uint64_t);
bool ff_pctx_drop_loop(uint64_t);
bool ff_pctx_index(uint64_t, uint64_t);
bool ff_pctx_loop(uint64_t, uint64_t *);
bool ff_pctx_matches(uint64_t, uint64_t, uint64_t *);
bool ff_pctx_op_state(uint64_t, uint64_t *);
bool ff_pctx_poll_context(uint64_t, uint64_t *);
bool ff_pctx_query_step(uint64_t, uint64_t *);
bool ff_pctx_release_query(uint64_t);
bool ff_pctx_request(uint64_t, uint64_t, uint64_t *);
bool ff_pctx_status(uint64_t, uint64_t *);
bool ff_pctx_step(uint64_t, uint64_t *);
bool ff_pctx_unref(uint64_t);
bool vive_pctx_connect(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_pctx_disconnect(uint64_t x0);
bool vive_pctx_query(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_pctx_state(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
#endif
