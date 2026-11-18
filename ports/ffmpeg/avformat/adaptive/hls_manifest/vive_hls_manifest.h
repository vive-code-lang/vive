/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HLS_MANIFEST_H
#define VIVE_HLS_MANIFEST_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_hlm_line(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_hlm_begin(uint64_t);
bool ff_vive_hlm_eof(uint64_t, uint64_t *);
bool ff_vive_hlm_ensure(uint64_t, uint64_t *);
bool ff_vive_hlm_clear(uint64_t, uint64_t);
bool ff_vive_hlm_attr(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_hlm_read_iv(uint64_t);
bool ff_vive_hlm_rendition(uint64_t);
bool ff_vive_hlm_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hlm_iv(uint64_t, uint64_t, uint64_t);
bool ff_vive_hlm_resolve(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hlm_free(uint64_t, uint64_t, uint64_t);
bool ff_vive_hlm_init(uint64_t, uint64_t);
bool ff_vive_hlm_property(uint64_t, uint64_t, uint64_t);
bool ff_vive_hlm_validate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hlm_notice(uint64_t, uint64_t, uint64_t);
bool ff_vive_hlm_commit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hlm_float(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hlm_variant(uint64_t, uint64_t *);
bool ff_vive_hlm_history(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hlm_history_time(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hlm_history_update(uint64_t, uint64_t);
bool ff_vive_hlm_finish(uint64_t);
bool vive_hls_manifest_parse(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
#endif
