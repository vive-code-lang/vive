/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVLOG_ROUTING_API_H
#define VIVE_AVLOG_ROUTING_API_H
#include <stdbool.h>
#include <stdint.h>

bool vive_avlog_route(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_avlog_once(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avlog_request(uint64_t, uint64_t);

bool ff_vlr_offset(uint64_t, uint64_t *);
bool ff_vlr_read(uint64_t, uint64_t, uint64_t *);
bool ff_vlr_store(uint64_t, uint64_t);
bool ff_vlr_callback(uint64_t *);
bool ff_vlr_forward(uint64_t, uint64_t);
bool ff_vlr_notice(uint64_t, uint64_t, uint64_t);
#endif
