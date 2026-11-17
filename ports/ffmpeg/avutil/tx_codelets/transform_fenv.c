/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libavutil/tx.h"

int main(int argc, char **argv)
{
    const int fft = argc == 2 && !strcmp(argv[1], "fft");
    if (!fft && argc != 1) return 2;
    /* Include both signs and payloads so the native rotation and carry can
     * be distinguished even when their public result is a NaN. */
    const uint32_t fbits[] = { 0, 0x80000000, 1, 0x80000001, 0x7f800000, 0xff800000,
                               0x7fc12345, 0xffc45678, 0x7f812345, 0xff845678 };
    const uint64_t dbits[] = { 0, UINT64_C(0x8000000000000000), 1, UINT64_C(0x8000000000000001),
                               UINT64_C(0x7ff0000000000000), UINT64_C(0xfff0000000000000),
                               UINT64_C(0x7ff8000000012345), UINT64_C(0xfff8000000045678),
                               UINT64_C(0x7ff0000000012345), UINT64_C(0xfff0000000045678) };
    const int cosine_lengths[] = { 2, 4, 6, 8, 14, 18, 30, 34, 64, 66 };
    /* At length 1031, FFmpeg computes coefficients during the transform. */
    const int prime_lengths[] = { 11, 17, 29, 1031 };
    const int *lengths = fft ? prime_lengths : cosine_lengths;
    const unsigned length_count = fft ? sizeof(prime_lengths) / sizeof(*prime_lengths)
                                      : sizeof(cosine_lengths) / sizeof(*cosine_lengths);
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const int native = av_get_cpu_flags();
    unsigned calls = 0;
    for (int cpu = 0; cpu < 2; cpu++) {
        av_force_cpu_flags(cpu ? native : 0);
        for (int type = AV_TX_FLOAT_DCT; type <= AV_TX_DOUBLE_DCT; type++)
        for (int inv = 0; inv <= 1; inv++)
        for (unsigned ni = 0; ni < length_count; ni++)
        for (int mode = 0; mode < 4; mode++) {
            const int n = lengths[ni], width = type == AV_TX_FLOAT_DCT ? 4 : 8;
            const size_t span = (2*n + 8) * width;
            AVTXContext *s = NULL;
            av_tx_fn transform = NULL;
            uint8_t *input = av_malloc(span), *output = av_malloc(span);
            if (!input || !output) return 2;
            fesetround(modes[mode]);
            enum AVTXType family = fft ? (width == 4 ? AV_TX_FLOAT_FFT : AV_TX_DOUBLE_FFT) : type;
            int rc = av_tx_init(&s, &transform, family, inv, n, NULL, AV_TX_UNALIGNED);
            if (rc < 0) {
                av_free(input);
                av_free(output);
                continue;
            }
            for (int shape = 0; shape < 3; shape++)
            for (int value = 0; value < 10; value++) {
                if (fft && n == 1031 && (cpu || shape == 1 || (value != 0 && value != 6))) continue;
                int at = shape == 0 ? 0 : shape == 1 ? n - 1 : n / 2;
                for (int j = 0; j < 2*n + 8; j++) {
                    double d = (j % 9 - 4) / 8.0;
                    float f = (float)d;
                    if (j == at || (shape == 2 && j == n - 1)) {
                        int k = j == at ? value : (value + 3) % 10;
                        if (width == 4) memcpy(input + j*width, &fbits[k], 4);
                        else            memcpy(input + j*width, &dbits[k], 8);
                    } else if (width == 4) {
                        memcpy(input + j*width, &f, 4);
                    } else {
                        memcpy(input + j*width, &d, 8);
                    }
                }
                memset(output, 0xa5, span);
                feclearexcept(FE_ALL_EXCEPT);
                errno = 0;
                transform(s, output, input, fft ? 2*width : width);
                int error = errno, flags = fetestexcept(FE_ALL_EXCEPT);
                printf("%d %d %d %d %d %d %d %d %x\n",
                       cpu, family, inv, n, mode, shape, value, error, flags);
                fwrite(input, 1, span, stdout);
                fwrite(output, 1, span, stdout);
                calls++;
            }
            av_tx_uninit(&s);
            av_free(input);
            av_free(output);
        }
    }
    av_force_cpu_flags(-1);
    fesetround(FE_TONEAREST);
    fprintf(stderr, "%u exceptional input transforms\n", calls);
    return calls ? 0 : 3;
}
