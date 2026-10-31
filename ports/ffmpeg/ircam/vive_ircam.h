/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IRCAM_H
#define VIVE_IRCAM_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ircam_probe(const uint8_t *, size_t);
bool vive_ircam_order(uint64_t, uint64_t *);
bool vive_ircam_open(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_ircam_put_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_ircam_round_rate(uint64_t, uint64_t *);
bool ff_vive_ircam_codec(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ircam_excessive_channels(uint64_t);
bool ff_vive_ircam_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

#endif
