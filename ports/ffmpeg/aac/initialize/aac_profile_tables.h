/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_initialize.h>

#if USE_FIXED
#define AAC_BOOT(name) ff_aac_fixed_boot_##name
#define AAC_START(name) vive_aac_fixed_##name
#else
#define AAC_BOOT(name) ff_aac_float_boot_##name
#define AAC_START(name) vive_aac_float_##name
#endif

bool AAC_BOOT(cube)(void) { AAC_RENAME(ff_cbrt_tableinit)(); return true; }
bool AAC_BOOT(sbr)(void) { AAC_RENAME(ff_aac_sbr_init)(); return true; }

bool AAC_BOOT(kbd)(uint64_t index, uint64_t alpha, uint64_t count)
{
#if USE_FIXED
    int32_t *const buffers[] = { aac_kbd_long_1024_fixed, aac_kbd_short_128_fixed,
                                 aac_kbd_long_960_fixed, aac_kbd_short_120_fixed };
#else
    float *const buffers[] = { ff_aac_kbd_long_1024, ff_aac_kbd_short_128,
                               aac_kbd_long_960, aac_kbd_short_120 };
#endif
    AAC_RENAME(ff_kbd_window_init)(buffers[index], alpha, count);
    return true;
}

bool AAC_BOOT(sine)(uint64_t index, uint64_t count)
{
#if USE_FIXED
#if !CONFIG_HARDCODED_TABLES
    int *const buffers[] = { sine_96_fixed, sine_120_fixed, sine_128_fixed, sine_480_fixed,
                             sine_512_fixed, sine_768_fixed, sine_960_fixed, sine_1024_fixed };
    sine_window_init_fixed(buffers[index], count);
#endif
#else
    float *const buffers[] = { sine_960, sine_120 };
    ff_sine_window_init(buffers[index], count);
#endif
    return true;
}

#if !USE_FIXED
bool ff_aac_float_boot_shared_sine(uint64_t index) { ff_init_ff_sine_windows(index); return true; }
bool ff_aac_float_boot_common(void) { ff_aac_float_common_init(); return true; }
#endif
