/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_aacet_put(uint64_t, uint64_t, uint64_t);
bool ff_vive_aacet_bands(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacet_params(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_aacet_index(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacet_set_index(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_aacet_offset(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacet_filter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacet_lpc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacet_energy(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacet_n(uint64_t, uint64_t, uint64_t);
bool ff_vive_aacet_assign(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_aacet_reflection(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacet_quant(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_aacet_publish(uint64_t, uint64_t);
bool vive_aacet_encode(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aacet_apply(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aacet_search(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, const uint8_t *, size_t);
bool vive_aacet_kernel(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
