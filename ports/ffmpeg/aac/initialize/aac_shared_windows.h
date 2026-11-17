/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_initialize.h>

bool ff_aac_boot_powers(void) { aac_tableinit(); return true; }
bool ff_aac_boot_shared_sine(uint64_t index) { ff_init_ff_sine_windows(index); return true; }
bool ff_aac_boot_shared_kbd(uint64_t index, uint64_t alpha, uint64_t length)
{
    float *const buffers[] = { ff_aac_kbd_long_1024, ff_aac_kbd_short_128 };
    ff_kbd_window_init(buffers[index], alpha, length);
    return true;
}
