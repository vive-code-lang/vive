/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SCC_H
#define VIVE_SCC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_scc_probe(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_scc_time(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_scc_words(const uint8_t *, size_t, uint64_t, uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_scc_probe_reader(uint64_t, uint64_t *);
bool vive_scc_read_header(uint64_t);
bool ff_vive_scc_peek(uint64_t, uint64_t *);
bool ff_vive_scc_take(uint64_t);
bool ff_vive_scc_prefix(uint64_t, uint64_t *);
bool ff_vive_scc_stream(uint64_t, uint64_t);
bool ff_vive_scc_line(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_scc_eof(uint64_t, uint64_t *);
bool ff_vive_scc_time(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_scc_words(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_scc_insert(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_scc_duration(uint64_t, uint64_t);
bool ff_vive_scc_finalize(uint64_t);

bool vive_scc_writer_begin(uint64_t);
bool vive_scc_writer_packet(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_scc_clock(uint64_t, uint64_t);
bool ff_vive_scc_signature(uint64_t);
bool ff_vive_scc_missing(uint64_t);
bool ff_vive_scc_timestamp(uint64_t, uint64_t);
bool ff_vive_scc_inside(uint64_t, uint64_t);
bool ff_vive_scc_byte(uint64_t, uint64_t);
bool ff_vive_scc_text(uint64_t);
bool ff_vive_scc_count(uint64_t, uint64_t);
bool ff_vive_scc_previous(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
