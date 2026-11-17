/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_EVC_DEMUX_H
#define VIVE_EVC_DEMUX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_evc_demux_probe(const uint8_t *src, size_t n, uint64_t *match);
bool vive_evc_demux_header(uint64_t job, uint64_t *result);
bool vive_evc_demux_packet(uint64_t job, const uint8_t *prefix, size_t n, uint64_t *result);
bool vive_evc_demux_close(uint64_t job, uint64_t *result);
bool ff_vive_evcdemux_find(uint64_t job, uint64_t *status);
bool ff_vive_evcdemux_stream(uint64_t job, uint64_t *status);
bool ff_vive_evcdemux_parameters(uint64_t job, uint64_t pts_bits, uint64_t num, uint64_t den);
bool ff_vive_evcdemux_alloc(uint64_t job, uint64_t *status);
bool ff_vive_evcdemux_copy(uint64_t job, uint64_t *status);
bool ff_vive_evcdemux_init(uint64_t job, uint64_t *status);
bool ff_vive_evcdemux_eof(uint64_t job, uint64_t *eof);
bool ff_vive_evcdemux_seekback(uint64_t job, uint64_t n, uint64_t *status);
bool ff_vive_evcdemux_prefix(uint64_t job, uint64_t n, uint64_t *status);
bool ff_vive_evcdemux_rewind(uint64_t job, uint64_t n);
bool ff_vive_evcdemux_nal(uint64_t job, uint64_t n, uint64_t *status);
bool ff_vive_evcdemux_send(uint64_t job, uint64_t *status);
bool ff_vive_evcdemux_receive(uint64_t job, uint64_t *status, uint64_t *again, uint64_t *eof);
bool ff_vive_evcdemux_log(uint64_t job, uint64_t sending);
bool ff_vive_evcdemux_free(uint64_t job);
#endif
