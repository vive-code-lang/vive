/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_DIRAC_H
#define VIVE_OGG_DIRAC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_ogg_dirac_parse(uint64_t context, const uint8_t *data, size_t size, uint64_t *status);
bool ff_vive_ogg_dirac_release(uint64_t context);
bool ff_vive_ogg_dirac_details(uint64_t context, uint64_t *num, uint64_t *den);
bool ff_vive_ogg_dirac_identify(uint64_t context);
bool ff_vive_ogg_dirac_fields(uint64_t context, uint64_t *valid_sar);
bool ff_vive_ogg_dirac_aspect(uint64_t context);
bool ff_vive_ogg_dirac_clock(uint64_t context, uint64_t num, uint64_t den);

bool vive_ogg_dirac_read(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_dirac_read_old(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t
                             *);
bool vive_ogg_dirac_granule(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_dirac_old_granule(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
