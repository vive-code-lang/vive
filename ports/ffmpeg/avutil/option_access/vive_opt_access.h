/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OPT_ACCESS_H
#define VIVE_OPT_ACCESS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ff_opt_write_target(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ff_opt_hex_view(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_ff_opt_copy_view(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_ff_opt_set_text(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_opt_set_hex(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_av_opt_binary(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_access_lookup(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_access_metadata(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_access_state_offset(uint64_t, uint64_t *);
bool ff_vive_access_state_at(uint64_t, uint64_t *);
bool ff_vive_access_report_type(uint64_t, uint64_t, uint64_t);
bool ff_vive_access_report_state(uint64_t, uint64_t);
bool ff_vive_access_report_deprecated(uint64_t, uint64_t, uint64_t);
bool ff_vive_access_take_text(uint64_t, uint64_t *);
bool ff_vive_access_put_text(uint64_t, uint64_t);
bool ff_vive_access_read_binary(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_access_put_binary(uint64_t, uint64_t, uint64_t);
bool ff_vive_access_malloc(uint64_t, uint64_t *);
bool ff_vive_access_strdup(uint64_t, uint64_t *);
bool ff_vive_access_free(uint64_t);
bool ff_vive_access_strlen(uint64_t, uint64_t *);
bool ff_vive_access_hex(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_access_copy(uint64_t, uint64_t, uint64_t);
#endif
