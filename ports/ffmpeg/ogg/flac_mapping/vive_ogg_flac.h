/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_FLAC_MAPPING_H
#define VIVE_OGG_FLAC_MAPPING_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ogg_flac_mapping_kind(const uint8_t *, size_t, uint64_t *);
bool vive_ogg_flac_mapping_header(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_flac_mapping_packet(uint64_t, const uint8_t *, size_t, uint64_t *);
bool vive_ogg_flac_mapping_legacy(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogf_info(uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_ogf_clock(uint64_t, uint64_t);
bool ff_vive_ogf_comments(uint64_t, const uint8_t *, size_t);
bool ff_vive_ogf_update(uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_ogf_open_parser(uint64_t);
bool ff_vive_ogf_open_decoder(uint64_t);
bool ff_vive_ogf_parameters(uint64_t, uint64_t *);
bool ff_vive_ogf_parse(uint64_t, uint64_t *);
bool ff_vive_ogf_free_parser(uint64_t);
bool ff_vive_ogf_free_decoder(uint64_t);
#endif
