/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_EXTRADATA_H
#define VIVE_EXTRADATA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_extra_remove(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_extra_extract(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_extra_metadata(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_extra_lcevc(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                      uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);

bool ff_vive_ed_log_obu(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ed_obus(uint64_t, uint64_t *);
bool ff_vive_ed_nals(uint64_t, uint64_t *);
bool ff_vive_ed_obu(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ed_nal(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ed_metadata(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ed_lcevc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ed_skipped(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ed_reserve_side(uint64_t, uint64_t);
bool ff_vive_ed_reserve_packet(uint64_t, uint64_t);
bool ff_vive_ed_copy_prefix(uint64_t, uint64_t);
bool ff_vive_ed_trim(uint64_t, uint64_t);
bool ff_vive_ed_append(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ed_start_code(uint64_t, uint64_t, uint64_t);
bool ff_vive_ed_replace(uint64_t, uint64_t);
bool ff_vive_ed_attach(uint64_t, uint64_t);
bool ff_vive_ed_reject(uint64_t, uint64_t);
bool ff_vive_ed_discard(uint64_t);
#endif
