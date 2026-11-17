/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"

__attribute__((constructor)) static void select_cpu(void)
{
    if (getenv("VIVE_FLOAT_PORTABLE")) av_force_cpu_flags(0);
}

#ifndef VIVE_FLOAT_CPU_ONLY
static unsigned alias_calls[3], window_calls[3], denied[3], requant_calls, positive_escapes, negative_escapes;
static unsigned stereo_calls, stereo_refused, dct_calls[3], dct_refused;
static uint64_t intensity_lines;
static unsigned hybrid_calls[2], hybrid_refused;
static bool active;

void mpa_probe_begin(void) { active = true; }
void mpa_probe_end(void)
{
    fprintf(stderr, "DSP %u %u %u %u %u %u %u %u\n", alias_calls[0], alias_calls[1],
            alias_calls[2], window_calls[0], window_calls[1], window_calls[2], denied[0], denied[1]);
    fprintf(stderr, "REQUANT %u %u %u %u\n", requant_calls, positive_escapes, negative_escapes, denied[2]);
    fprintf(stderr, "STEREO %u %llu %u\n", stereo_calls, (unsigned long long)intensity_lines, stereo_refused);
    fprintf(stderr, "DCT %u %u %u %u\n", dct_calls[0], dct_calls[1], dct_calls[2], dct_refused);
    fprintf(stderr, "HYBRID %u %u %u\n", hybrid_calls[0], hybrid_calls[1], hybrid_refused);
    active = false;
}

bool __real_vive_mp3_requant_float(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                   const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *,
                                   size_t, uint64_t, uint64_t, uint64_t *);
bool __wrap_vive_mp3_requant_float(const uint8_t *quant, size_t nq, const uint8_t *exp, size_t ne,
                                   const uint8_t *small, size_t ns, const uint8_t *shifts, size_t nshift,
                                   const uint8_t *mant, size_t nm, uint8_t *scratch, size_t nwork,
                                   uint8_t *out, size_t no, uint64_t pairs, uint64_t endian, uint64_t *count)
{
    const bool attempt = active && !denied[2] && getenv("VIVE_FLOAT_REFUSE");
    uint8_t saved[576 * sizeof(float)];
    if (attempt) {
        assert(no == sizeof(saved));
        memcpy(saved, out, no);
        *count = 107;
        assert(!fesetround(FE_UPWARD));
    }
    bool ok = __real_vive_mp3_requant_float(quant, nq, exp, ne, small, ns, shifts, nshift, mant, nm,
                                            scratch, nwork, out, no, pairs, endian, count);
    if (attempt) assert(!fesetround(FE_TONEAREST));
    if (active) {
        if (!ok) {
            assert(attempt && *count == 107 && !memcmp(saved, out, no));
            denied[2]++;
        } else {
            assert(*count == 576);
            requant_calls++;
            for (size_t i = 0; i < nq; i += 2) {
                int sample = (int16_t)(quant[i] | (unsigned)quant[i + 1] << 8);
                positive_escapes += sample >= 15;
                negative_escapes += sample <= -15;
            }
        }
    }
    return ok;
}

bool __real_vive_mp3_stereo_float(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                  uint64_t *);
bool __wrap_vive_mp3_stereo_float(uint8_t *left, size_t nl, uint8_t *right, size_t nr,
                                  const uint8_t *factors, size_t ns, uint64_t rate, uint64_t block,
                                  uint64_t mixed, uint64_t lsf, uint64_t compress, uint64_t mode,
                                  uint64_t big, uint64_t *lines)
{
    const bool reject = active && mode && !stereo_refused && getenv("VIVE_FLOAT_REFUSE");
    uint8_t saved_left[2304], saved_right[2304];
    if (reject) {
        assert(nl == sizeof(saved_left) && nr == sizeof(saved_right));
        memcpy(saved_left, left, nl);
        memcpy(saved_right, right, nr);
        *lines = 107;
        assert(!fesetround(FE_UPWARD));
    }
    bool ok = __real_vive_mp3_stereo_float(left, nl, right, nr, factors, ns, rate, block,
                                            mixed, lsf, compress, mode, big, lines);
    if (reject) {
        assert(!fesetround(FE_TONEAREST));
        assert(!ok && *lines == 107 && !memcmp(saved_left, left, nl) && !memcmp(saved_right, right, nr));
        stereo_refused++;
    } else if (active) {
        assert(ok && *lines <= 576);
        stereo_calls++;
        intensity_lines += *lines;
    }
    return ok;
}

bool __real_vive_mp3_antialias_float(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool __wrap_vive_mp3_antialias_float(uint8_t *plane, size_t len, uint8_t *scratch, size_t capacity,
                                     uint64_t block, uint64_t mixed, uint64_t big, uint64_t *count)
{
    const int reject = active && !denied[0] && (block != 2 || mixed) && getenv("VIVE_FLOAT_REFUSE");
    uint8_t saved[2304];
    if (reject) {
        assert(len == sizeof(saved));
        memcpy(saved, plane, len);
        *count = 107;
        assert(!fesetround(FE_UPWARD));
    }
    bool ok = __real_vive_mp3_antialias_float(plane, len, scratch, capacity, block, mixed, big, count);
    if (reject) {
        assert(!fesetround(FE_TONEAREST));
        assert(!ok && *count == 107 && !memcmp(saved, plane, len));
        denied[0]++;
    } else if (active) {
        assert(ok);
        alias_calls[*count == 0 ? 0 : *count == 1 ? 1 : 2]++;
    }
    return ok;
}

bool __real_vive_mp3_imdct_float(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                 const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t *);
bool __wrap_vive_mp3_imdct_float(uint8_t *in, size_t n, uint8_t *overlap, size_t nh,
                                 uint8_t *out, size_t no, const uint8_t *windows, size_t nw,
                                 uint8_t *scratch, size_t ns, uint64_t block, uint64_t mixed,
                                 uint64_t big, uint64_t packed, uint64_t fused, uint64_t *bands)
{
    const bool reject = active && !hybrid_refused && getenv("VIVE_FLOAT_REFUSE");
    uint8_t saved_in[2304], saved_history[2304], saved_out[2304];
    if (reject) {
        assert(n == sizeof(saved_in) && nh == sizeof(saved_history) && no == sizeof(saved_out));
        memcpy(saved_in, in, n);
        memcpy(saved_history, overlap, nh);
        memcpy(saved_out, out, no);
        *bands = 107;
        assert(!fesetround(FE_UPWARD));
    }
    bool ok = __real_vive_mp3_imdct_float(in, n, overlap, nh, out, no, windows, nw, scratch, ns,
                                          block, mixed, big, packed, fused, bands);
    if (reject) {
        assert(!fesetround(FE_TONEAREST));
        assert(!ok && *bands == 107 && !memcmp(saved_in, in, n) &&
               !memcmp(saved_history, overlap, nh) && !memcmp(saved_out, out, no));
        hybrid_refused++;
    } else if (active) {
        assert(ok && *bands <= 32 && packed < 2);
        hybrid_calls[packed]++;
    }
    return ok;
}

bool __real_vive_mp3_dct32_float(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                 uint64_t, uint64_t *);
bool __wrap_vive_mp3_dct32_float(const uint8_t *src, size_t ns, uint8_t *dst, size_t nd,
                                 uint8_t *scratch, size_t nt, uint64_t profile, uint64_t *count)
{
    const bool reject = active && !dct_refused && getenv("VIVE_FLOAT_REFUSE");
    if (reject) {
        memset(dst, 0x5c, nd);
        *count = 107;
        assert(!fesetround(FE_UPWARD));
    }
    bool ok = __real_vive_mp3_dct32_float(src, ns, dst, nd, scratch, nt, profile, count);
    if (reject) {
        assert(!fesetround(FE_TONEAREST));
        assert(!ok && *count == 107);
        for (size_t i = 0; i < nd; ++i) assert(dst[i] == 0x5c);
        dct_refused++;
    } else if (active) {
        assert(ok && profile < 3 && *count == 32);
        dct_calls[profile]++;
    }
    return ok;
}

bool __real_vive_mp3_float_window(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *,
                                  size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool __wrap_vive_mp3_float_window(const uint8_t *hist, size_t nh, const uint8_t *dct, size_t nd,
                                  const uint8_t *window, size_t nw, uint8_t *out, size_t no,
                                  uint64_t path, uint64_t dither, uint64_t *count)
{
    const int reject = active && !denied[1] && getenv("VIVE_FLOAT_REFUSE");
    if (reject) {
        memset(out, 0x5c, no);
        *count = 107;
        assert(!fesetround(FE_UPWARD));
    }
    bool ok = __real_vive_mp3_float_window(hist, nh, dct, nd, window, nw, out, no, path, dither, count);
    if (reject) {
        assert(!fesetround(FE_TONEAREST));
        assert(!ok && *count == 107);
        for (size_t i = 0; i < no; i++) assert(out[i] == 0x5c);
        denied[1]++;
    } else if (active) {
        assert(ok && path <= 6 && *count == 32);
        window_calls[path == 4 ? 1 : path >= 3 ? 0 : path]++;
    }
    return ok;
}
#endif
