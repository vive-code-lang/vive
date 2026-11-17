/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include "libavutil/log.h"
#include "libavutil/opt.h"
#include "libswresample/swresample.h"

int main(void)
{
    const int methods[] = {1,2,3,65,66,67,68,69,70,71};
    const int rates[] = {16000, 44100, 48000};
    const int chunks[] = {23, 0, 1, 83, 18, 3, 2, 108};
    AVChannelLayout stereo = AV_CHANNEL_LAYOUT_STEREO;
    float samples[256][2];
    uint32_t seed = 71927;
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 0; i < 256; ++i)
        for (int ch = 0; ch < 2; ++ch) {
            seed = seed * 1664525u + 1013904223u;
            samples[i][ch] = (int32_t)seed / 2098105233.0f;
        }
    for (size_t m = 0; m < sizeof(methods)/sizeof(*methods); ++m)
        for (size_t r = 0; r < sizeof(rates)/sizeof(*rates); ++r) {
            SwrContext *s = NULL;
            if (swr_alloc_set_opts2(&s, &stereo, AV_SAMPLE_FMT_S16, rates[r],
                                    &stereo, AV_SAMPLE_FMT_FLT, 44100, 0, NULL) < 0 ||
                av_opt_set_int(s, "dither_method", methods[m], 0) < 0 || swr_init(s) < 0)
                return 2;
            int pos = 0;
            for (size_t c = 0; c < sizeof(chunks)/sizeof(*chunks) + 2; c++) {
                int n = c < sizeof(chunks)/sizeof(*chunks) ? chunks[c] : 0;
                const uint8_t *src = (const uint8_t *)&samples[pos];
                int16_t frame[256][2];
                uint8_t *dst = (uint8_t *)frame;
                int out = swr_convert(s, &dst, c == 2 ? 0 : 256,
                                      c < sizeof(chunks)/sizeof(*chunks) ? &src : NULL, n);
                int64_t delay = swr_get_delay(s, rates[r]);
                if (out < 0) return 3;
                fwrite(&out, sizeof(out), 1, stdout);
                fwrite(&delay, sizeof(delay), 1, stdout);
                fwrite(frame, sizeof(*frame), out, stdout);
                pos += n;
            }
            swr_free(&s);
        }
    return ferror(stdout) != 0;
}
