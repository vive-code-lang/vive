/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_aacpn_statistics(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_aacpn_band(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_aacpn_remove(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacpn_energy(uint64_t, uint64_t, uint64_t);
bool ff_vive_aacpn_substitute(uint64_t, uint64_t);
bool ff_vive_aacpn_log(uint64_t, uint64_t *);
bool ff_vive_aacpn_amplitude(uint64_t, uint64_t *);
bool ff_vive_aacpn_dot(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacpn_scale(uint64_t, uint64_t, uint64_t);
bool ff_vive_aacpn_assess(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aacpn_cutoff(uint64_t, uint64_t, uint64_t *);
bool vive_aacpn_analyze(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
