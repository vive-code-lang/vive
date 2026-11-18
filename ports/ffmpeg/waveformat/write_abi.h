/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WAVEFORMAT_WRITE_ABI_H
#define VIVE_WAVEFORMAT_WRITE_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_wavefmt_write_header(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wf_out_tell(uint64_t, uint64_t *);
bool ff_vive_wf_out_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wf_out_facts(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wf_out_message(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_wf_out8(uint64_t, uint64_t);
bool ff_vive_wf_out16(uint64_t, uint64_t);
bool ff_vive_wf_out32(uint64_t, uint64_t);
bool ff_vive_wf_out_guid(uint64_t);
bool ff_vive_wf_out_extra(uint64_t);
bool ff_vive_wf_out_generated(uint64_t, const uint8_t *, size_t);
#endif
