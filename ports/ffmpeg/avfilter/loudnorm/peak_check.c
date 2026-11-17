/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/intfloat.h"
#include "libavutil/intreadwrite.h"

/* Keep the pinned filter as the independent reference. */
#define ff_af_loudnorm ff_reference_loudnorm
#include "libavfilter/af_loudnorm.c"

bool vive_loudnorm_peak(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static int compare(enum LimiterState phase, int channels, int mode)
{
    enum { RING = 4096, FRAMES = 201, MAX_CH = 2 };
    double stock[RING * MAX_CH], checked[RING * MAX_CH];
    double expected[FRAMES * MAX_CH], actual[FRAMES * MAX_CH], previous[MAX_CH] = {0};
    uint8_t state[64] = {0};
    LoudNormContext s = {
        .limiter_buf = stock, .limiter_buf_size = RING * channels,
        .limiter_buf_index = (RING - 80) * channels, .frame_type = INNER_FRAME,
        .target_tp = .75, .limiter_state = phase, .env_index = (RING - 50) * channels,
        .env_cnt = 31, .attack_length = 1920, .release_length = 3100,
    };
    size_t samples = RING * channels, count = FRAMES * channels;
    if (fesetround(mode))
        return 1;
    s.gain_reduction[0] = phase == ATTACK ? 1 : .38;
    s.gain_reduction[1] = phase == ATTACK ? .38 : 1;
    for (size_t i = 0; i < samples; i++)
        stock[i] = ((int)((i * 913) % 157) - 78) / 256.;
    memcpy(checked, stock, samples * sizeof(*stock));
    AV_WL64(state, phase);
    AV_WL64(state + 8, av_double2int(s.gain_reduction[0]));
    AV_WL64(state + 16, av_double2int(s.gain_reduction[1]));
    AV_WL64(state + 32, s.env_index);
    AV_WL64(state + 40, s.env_cnt);
    AV_WL64(state + 48, s.attack_length);
    AV_WL64(state + 56, s.release_length);

    true_peak_limiter(&s, expected, FRAMES, channels);
    if (!vive_loudnorm_peak((uint8_t *)checked, samples * sizeof(*checked),
                            (uint8_t *)previous, channels * sizeof(*previous), state, sizeof(state),
                            (uint8_t *)actual, count * sizeof(*actual), av_double2int(s.target_tp),
                            s.limiter_buf_index, FRAMES, channels, 0, HAVE_BIGENDIAN))
        return 1;
    if (AV_RL64(state + 32) != (unsigned)s.env_index || AV_RL64(state + 40) != (unsigned)s.env_cnt ||
        memcmp(actual, expected, count * sizeof(*actual)) || memcmp(checked, stock, samples * sizeof(*checked))) {
        fprintf(stderr, "limiter ramp differs for phase %d, %d channels, rounding mode %d\n", phase, channels, mode);
        return 1;
    }
    return 0;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(modes); i++)
        for (int channels = 1; channels <= 2; channels++)
            if (compare(ATTACK, channels, modes[i]) || compare(RELEASE, channels, modes[i]))
                return 1;
    puts("loudnorm: 16 matching attack/release envelopes across ring wrap and four rounding modes");
    return 0;
}
