/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_INITIALIZE_H
#define VIVE_AAC_INITIALIZE_H
#include <stdbool.h>
#include <stdint.h>

bool vive_aac_boot_kbd(uint64_t, uint64_t *, uint64_t *);
bool vive_aac_boot_books(uint64_t);
bool vive_aac_boot_common(void);
bool vive_aac_boot_float(void);
bool vive_aac_boot_latm(uint64_t, uint64_t *);
bool ff_aac_boot_latm_base(uint64_t, uint64_t *, uint64_t *);
bool ff_aac_boot_latm_ready(uint64_t, uint64_t);
bool ff_aac_boot_spectral(uint64_t, uint64_t, uint64_t);
bool ff_aac_boot_scale(uint64_t);
bool ff_aac_boot_base_books(void);
bool ff_aac_boot_sbr_books(void);
bool ff_aac_boot_ps_books(void);
bool ff_aac_boot_powers(void);
bool ff_aac_boot_shared_kbd(uint64_t, uint64_t, uint64_t);
bool ff_aac_boot_shared_sine(uint64_t);
bool ff_aac_float_boot_shared_sine(uint64_t);
bool ff_aac_float_boot_common(void);

#define VIVE_AAC_DECLARE_PROFILE(kind) \
    bool vive_aac_##kind##_open(uint64_t job, uint64_t *result); \
    bool vive_aac_##kind##_tables(void); \
    bool ff_aac_##kind##_boot_format(uint64_t job); \
    bool ff_aac_##kind##_boot_dsp(uint64_t job); \
    bool ff_aac_##kind##_boot_syntax(uint64_t job); \
    bool ff_aac_##kind##_boot_allocate(uint64_t job); \
    bool ff_aac_##kind##_boot_once(void); \
    bool ff_aac_##kind##_boot_open(uint64_t job, uint64_t *result); \
    bool ff_aac_##kind##_boot_cube(void); \
    bool ff_aac_##kind##_boot_sbr(void); \
    bool ff_aac_##kind##_boot_sine(uint64_t index, uint64_t count); \
    bool ff_aac_##kind##_boot_kbd(uint64_t index, uint64_t alpha, uint64_t count)

VIVE_AAC_DECLARE_PROFILE(float);
VIVE_AAC_DECLARE_PROFILE(fixed);
#undef VIVE_AAC_DECLARE_PROFILE
#endif
