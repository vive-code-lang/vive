/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <fenv.h>
#include "libavcodec/aactab.h"
#include "libavcodec/cbrt_data.h"
#include "libavcodec/kbdwin.h"
#include "libavcodec/sinewin.h"
#undef SINETABLE
#include "libavcodec/sinewin_fixed_tablegen.h"
#include "libavutil/intfloat.h"

static void output(const void *array, size_t size)
{
    int raised = fetestexcept(FE_ALL_EXCEPT);
    fwrite(&raised, sizeof(raised), 1, stdout);
    fwrite(array, 1, size, stdout);
    feclearexcept(FE_ALL_EXCEPT);
}

int main(int argc, char **argv)
{
    static const int rounding[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    static const float alpha[] = { 0, 0.25f, 4, 6, -6, 10 };
    static const int sizes[] = { 1, 2, 3, 31, 32, 95, 120, 127, 128, 255, 480, 512, 768, 960, 1023, 1024 };
    if (argc != 2 || fesetround(rounding[atoi(argv[1])])) return 2;
    float window[1024];
    int32_t fixed[1024];
    for (size_t n = 0; n < sizeof(sizes)/sizeof(*sizes); n++) {
        const int count = sizes[n];
        for (size_t a = 0; a < sizeof(alpha)/sizeof(*alpha); a++) {
            ff_kbd_window_init(window, alpha[a], count);
            output(window, count * 4);
            ff_kbd_window_init_fixed(fixed, alpha[a], count);
            output(fixed, count * 4);
        }
        ff_sine_window_init(window, count);
        output(window, count * 4);
#if !CONFIG_HARDCODED_TABLES
        sine_window_init_fixed(fixed, count);
        output(fixed, count * 4);
#endif
    }
#if !CONFIG_HARDCODED_TABLES
    double odd[TMP_LUT_SIZE];
    ff_cbrt_dbl_tableinit(odd);
    output(odd, sizeof(odd));
    ff_cbrt_tableinit();
    ff_cbrt_tableinit_fixed();
#endif
    output(ff_cbrt_tab, sizeof(ff_cbrt_tab));
    output(ff_cbrt_tab_fixed, sizeof(ff_cbrt_tab_fixed));
    ff_aac_float_common_init();
    output(ff_aac_pow2sf_tab, sizeof(ff_aac_pow2sf_tab));
    output(ff_aac_pow34sf_tab, sizeof(ff_aac_pow34sf_tab));
    return ferror(stdout);
}
