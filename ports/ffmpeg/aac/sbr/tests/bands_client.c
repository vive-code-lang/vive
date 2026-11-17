/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/aac.h"
#include "libavcodec/sbr.h"
#include "libavcodec/aacsbr.h"
#include "libavcodec/aacsbrdata.h"
#include "libavcodec/aac/aacdec.h"
#include "libavutil/avassert.h"
#include "libavutil/qsort.h"

#define sbr_make_f_tablelim stock_limiter
#define sbr_make_f_master stock_master
#define sbr_make_f_derived stock_derived
#define sbr_hf_calc_npatches stock_patches
#include "stock_bands.inc"
#undef sbr_make_f_tablelim
#undef sbr_make_f_master
#undef sbr_make_f_derived
#undef sbr_hf_calc_npatches
#include "aac_sbr_bands_adapter.h"

static char messages[2][144];
static unsigned side;
static void capture(void *ctx, int level, const char *fmt, va_list ap)
{
    vsnprintf(messages[side], sizeof(messages[side]), fmt, ap);
}

static const char *difference(const SpectralBandReplication *a, const SpectralBandReplication *b)
{
#define COMPARE(member) if (memcmp(&a->member, &b->member, sizeof(a->member))) return #member
    COMPARE(k); COMPARE(kx); COMPARE(m); COMPARE(n); COMPARE(n_q); COMPARE(n_lim);
    COMPARE(n_master); COMPARE(f_master); COMPARE(f_tablelow); COMPARE(f_tablehigh);
    COMPARE(f_tablenoise); COMPARE(f_tablelim); COMPARE(num_patches);
    COMPARE(patch_num_subbands); COMPARE(patch_start_subband);
#undef COMPARE
    return NULL;
}

int main(void)
{
    static const int rates[] = { 16000, 22050, 24000, 32000, 44100, 48000, 64000, 88200,
                                 96000, 128000, 176400, 192000, 30000 };
    static SpectralBandReplication s[2];
    static AACDecContext ac;
    unsigned cases = 0, completed = 0, master_refusals = 0, derived_refusals = 0;
    av_log_set_callback(capture);
    for (unsigned r = 0; r < FF_ARRAY_ELEMS(rates); r++)
        for (unsigned start = 0; start < 16; start++)
            for (unsigned stop = 0; stop <= 16; stop++)
                for (unsigned scale = 0; scale < 4; scale++)
                    for (unsigned alter = 0; alter < 2; alter++) {
                        unsigned mix = cases++ * 2654435761u;
                        int upper[2], lower[2] = { 0 };
                        memset(messages, 0, sizeof(messages));
                        for (side = 0; side < 2; side++) {
                            SpectralBandReplication *v = s + side;
                            v->sample_rate = rates[r];
                            v->bs_limiter_bands = mix >> 30;
                            v->spectrum_params = (SpectrumParameters){
                                .bs_start_freq = start, .bs_stop_freq = stop,
                                .bs_xover_band = (mix >> 21) & 7, .bs_freq_scale = scale,
                                .bs_alter_scale = alter, .bs_noise_bands = (mix >> 15) & 3,
                            };
                            upper[side] = (side ? sbr_make_f_master : stock_master)(&ac, v, &v->spectrum_params);
                            if (upper[side] < 0) continue;
                            if (!side) {
                                lower[0] = stock_derived(&ac, v);
                            } else {
                                lower[1] = sbr_derive_bands(&ac, v);
                                if (lower[1] == 0) {
                                    if (sbr_hf_calc_npatches(&ac, v) < 0)
                                        lower[1] = -1;
                                    else
                                        sbr_make_f_tablelim(v);
                                }
                            }
                        }
                        const char *diff = difference(s, s + 1);
                        if (upper[0] != upper[1] || lower[0] != lower[1] || diff || strcmp(messages[0], messages[1])) {
                            fprintf(stderr, "%s at %d Hz, start %u stop %u scale %u alter %u. "
                                    "master %d/%d derived %d/%d. '%s' / '%s'\n",
                                    diff ? diff : "status/log", rates[r], start, stop, scale, alter,
                                    upper[0], upper[1], lower[0], lower[1], messages[0], messages[1]);
                            return 1;
                        }
                        if (upper[0] < 0) master_refusals++;
                        else if (lower[0] < 0) derived_refusals++;
                        else completed++;
                    }
    printf("%u SBR band configurations (%u complete, %u master and %u derived refusals), fixed=%d\n",
           cases, completed, master_refusals, derived_refusals, USE_FIXED);
    return 0;
}
