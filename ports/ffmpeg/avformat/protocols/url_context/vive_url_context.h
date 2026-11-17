/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_URL_CONTEXT_H
#define VIVE_URL_CONTEXT_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include "client_host.h"

bool ff_vive_ctx_capabilities(uint64_t, uint64_t *);
bool ff_vive_ctx_close_protocol(uint64_t, uint64_t *);
bool ff_vive_ctx_net_close(uint64_t);
bool ff_vive_ctx_dispose(uint64_t, uint64_t);
bool ff_vive_ctx_connect_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ctx_matches(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ctx_notice(uint64_t, uint64_t);
bool ff_vive_ctx_options(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ctx_open_protocol(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ctx_mark(uint64_t, uint64_t);
bool ff_vive_ctx_test_seek(uint64_t, uint64_t *);
bool ff_vive_ctx_net_init(uint64_t *);
bool ff_vive_ctx_storage(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ctx_trim_options(uint64_t, uint64_t, uint64_t);
bool ff_vive_ctx_inline(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ctx_candidates(uint64_t, uint64_t *);
bool ff_vive_ctx_candidate(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ctx_equal_scheme(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ctx_drop_table(uint64_t);
bool ff_vive_ctx_missing_tls(uint64_t);
bool ff_vive_ctx_alloc(uint64_t, uint64_t *);
bool ff_vive_ctx_connect(uint64_t, uint64_t *);
bool ff_vive_ctx_close(uint64_t, uint64_t *);
bool ff_vive_ctx_seek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ctx_errors(uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ctx_interrupted(uint64_t, uint64_t *);
bool ff_vive_ctx_transfer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ctx_clock(uint64_t *);
bool ff_vive_ctx_pause(uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_url_context_close(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_url_context_connect(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_url_context_create(uint64_t x0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_url_context_lookup(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t *result);
bool vive_url_context_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_url_context_seek(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_url_context_size(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_url_context_transfer(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_url_context_scheme(const uint8_t *p0, size_t n0, uint64_t *result0, uint64_t *result1);
#endif
#endif
