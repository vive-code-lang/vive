/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile against the pinned, unpatched FFmpeg tree.  All signal decisions
 * come from its registered filter translation unit; this fixture supplies
 * the AVFrame plane arrays that normally sit between its FFT and inverse FFT. */
#include "libavfilter/af_surround.c"

__attribute__((visibility("default")))
void sr_oracle(int mode, int bins, float *input, float *output, float *history,
               float *scene, const float *spread_x, const float *spread_y,
               float smooth, float angle, float focus, int lfe, int subtract,
               float low, float high)
{
    float positions[9][bins], factors[SC_NB][bins], mags[SC_NB][bins], phases[SC_NB][bins];
    uint8_t *in[6], *out[SC_NB], *fac[SC_NB], *mag[SC_NB], *ph[SC_NB], *hist[SC_NB];
    AVFrame inputs = {.extended_data = in}, outputs = {.extended_data = out};
    AVFrame weights = {.extended_data = fac}, gains = {.extended_data = mag};
    AVFrame angles = {.extended_data = ph}, state = {.extended_data = hist};
    AudioSurroundContext s = {
        .rdft_size = bins, .output_lfe = lfe, .create_lfe = 1, .lfe_mode = subtract,
        .lowcut = low, .highcut = high, .angle = angle, .focus = focus, .smooth = smooth,
        .input = &inputs, .output = &outputs, .factors = &weights, .output_mag = &gains,
        .output_ph = &angles, .sfactors = &state, .x_pos = positions[0], .y_pos = positions[1],
        .mag_total = positions[2], .c_mag = positions[3], .lfe_mag = positions[4],
        .l_phase = positions[5], .r_phase = positions[6], .c_phase = positions[7],
        .lfe_phase = positions[8], .upmix_5_0 = upmix_7_1_5_0_side, .upmix_5_1 = upmix_7_1_5_1,
        .out_ch_layout = AV_CHANNEL_LAYOUT_MASK(SC_NB, AV_CH_LAYOUT_7POINT1 | AV_CH_BACK_CENTER),
    };
    AVFilterContext ctx = {.priv = &s};
    void (*const analyze[])(AVFilterContext *) = {
        filter_stereo, filter_2_1, filter_surround, filter_5_0_side, filter_5_1_side, filter_5_1_back,
    };
    for (int i = 0; i < 6; i++)
        in[i] = (uint8_t *)(input + 2 * bins * i);
    for (int i = 0; i < SC_NB; i++) {
        s.f_x[i] = spread_x[i];
        s.f_y[i] = spread_y[i];
        fac[i] = (uint8_t *)factors[i];
        mag[i] = (uint8_t *)mags[i];
        ph[i] = (uint8_t *)phases[i];
        hist[i] = (uint8_t *)(history + bins * i);
        /* The 7.1 outputs use side L/R immediately after back R. */
        int role = mode >= 3 && i >= 6 ? (i < 8 ? i + 1 : SC_BC) : i;
        out[i] = (uint8_t *)(output + 2 * bins * role);
    }

    analyze[mode](&ctx);
    if (mode < 3) {
        void (*const synth[])(AVFilterContext *, int) = {stereo_upmix, l2_1_upmix, surround_upmix};
        for (int i = 0; i < SC_NB; i++)
            synth[mode](&ctx, i);
        for (int i = 0; i < 9; i++) {
            const float *field = i == 8 && mode != 1 ? s.c_phase : positions[i];
            for (int n = 0; n < bins; n++)
                scene[16 * n + i] = field[n];
        }
    }
}
