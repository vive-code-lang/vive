/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ARGO_CVG_H
#define VIVE_ARGO_CVG_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_cvg_probe(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_cvg_header(uint64_t, const uint8_t *, size_t, uint8_t *, size_t);
bool vive_cvg_packet(uint64_t, uint64_t *);
bool vive_cvg_seek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cvg_write_init(uint64_t, uint64_t, uint64_t *);
bool vive_cvg_write_header(uint64_t, uint64_t *);
bool vive_cvg_write_packet(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_cvg_write_trailer(uint64_t, uint64_t *);

bool ff_vive_cvg_read_exact(uint64_t, uint8_t *, size_t);
bool ff_vive_cvg_seekable(uint64_t, uint64_t *);
bool ff_vive_cvg_header_error(uint64_t, uint64_t);
bool ff_vive_cvg_metadata(uint64_t, uint64_t, uint64_t);
bool ff_vive_cvg_trace_override(uint64_t, const uint8_t *, size_t);
bool ff_vive_cvg_fields(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cvg_counts(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cvg_set_counts(uint64_t, uint64_t, uint64_t);
bool ff_vive_cvg_packet_time(uint64_t, uint64_t, uint64_t);
bool ff_vive_cvg_error(uint64_t, uint64_t *);
bool ff_vive_cvg_output_params(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cvg_output_flags(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cvg_output_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cvg_save_state(uint64_t, uint64_t, uint64_t);
bool ff_vive_cvg_warning(uint64_t, uint64_t);
bool ff_vive_cvg_write32(uint64_t, uint64_t);
bool ff_vive_cvg_append(uint64_t, const uint8_t *, size_t);
bool ff_vive_cvg_rewind(uint64_t, uint64_t *);
bool ff_vive_cvg_trace(uint64_t, uint64_t, uint64_t);
#endif
