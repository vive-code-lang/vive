/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_OPUS_REGISTERED_H
#define VIVE_OGG_OPUS_REGISTERED_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ogg_opus_ident(const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_ogg_opus_header(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_opus_kind(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ogg_opus_anchor(const uint8_t *, size_t, uint64_t, const uint8_t *,
                          size_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_opus_clock(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *);

bool vive_ogg_opus_read_header(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_opus_read_packet(uint64_t, const uint8_t *, size_t, uint64_t, const uint8_t *,
                               size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_ogg_opus_allocate(uint64_t raw, uint64_t *state);
bool ff_vive_ogg_opus_classify(uint64_t raw);
bool ff_vive_ogg_opus_channels_warning(uint64_t raw);
bool ff_vive_ogg_opus_fields(uint64_t raw, uint64_t channels, uint64_t pre);
bool ff_vive_ogg_opus_extra(uint64_t raw, const uint8_t *packet, size_t size, uint64_t *code);
bool ff_vive_ogg_opus_rate(uint64_t raw, uint64_t rate, uint64_t preroll);
bool ff_vive_ogg_opus_need_comments(uint64_t raw, uint64_t count);
bool ff_vive_ogg_opus_comment(uint64_t raw, const uint8_t *packet, size_t size);
bool ff_vive_ogg_opus_update(uint64_t raw, const uint8_t *packet, size_t size, uint64_t *code);
bool ff_vive_ogg_opus_granule_warning(uint64_t raw, uint64_t granule);
bool ff_vive_ogg_opus_corrupt(uint64_t raw);
bool ff_vive_ogg_opus_start(uint64_t raw, uint64_t origin);
bool ff_vive_ogg_opus_timestamps(uint64_t raw, uint64_t stamp);
bool ff_vive_ogg_opus_duration(uint64_t raw, uint64_t next, uint64_t duration);
bool ff_vive_ogg_opus_trim(uint64_t raw, uint64_t trim, uint64_t visible);
#endif
