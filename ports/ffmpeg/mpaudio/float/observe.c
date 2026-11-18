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
enum { RQ, STEREO, AA, HYBRID, DCT, WINDOW, STAGES };
static unsigned strict_declines[STAGES], ambient_calls[STAGES];


void mpa_probe_begin(void) { active = true; }
void mpa_probe_end(void)
{
    fprintf(stderr, "DSP %u %u %u %u %u %u %u %u\n", alias_calls[0], alias_calls[1],
            alias_calls[2], window_calls[0], window_calls[1], window_calls[2], denied[0], denied[1]);
    fprintf(stderr, "REQUANT %u %u %u %u\n", requant_calls, positive_escapes, negative_escapes, denied[2]);
    fprintf(stderr, "STEREO %u %llu %u\n", stereo_calls, (unsigned long long)intensity_lines, stereo_refused);
    fprintf(stderr, "DCT %u %u %u %u\n", dct_calls[0], dct_calls[1], dct_calls[2], dct_refused);
    fprintf(stderr, "HYBRID %u %u %u\n", hybrid_calls[0], hybrid_calls[1], hybrid_refused);
    for (unsigned stage = 0; stage < STAGES; stage++)
        assert(strict_declines[stage] == ambient_calls[stage]);
    fprintf(stderr, "AMBIENT %u %u %u %u %u %u\n", ambient_calls[RQ], ambient_calls[STEREO],
            ambient_calls[AA], ambient_calls[HYBRID], ambient_calls[DCT], ambient_calls[WINDOW]);
    active = false;
}

/* Each stage has a strict root and an ambient root with the same ABI.
   Redirect both from the decoder so a successful fallback is observable. */

#define EXPAND_MPA_ARGS(...) __VA_ARGS__
#define PROFILED(strict_name, host_name, params, args) \
    extern bool __real_##strict_name params, __real_##host_name params; \
    static bool score_##strict_name(bool host, bool (*call) params, EXPAND_MPA_ARGS params); \
    bool __wrap_##strict_name params { \
        return score_##strict_name(false, __real_##strict_name, EXPAND_MPA_ARGS args); \
    } \
    bool __wrap_##host_name params { \
        return score_##strict_name(true, __real_##host_name, EXPAND_MPA_ARGS args); \
    } \
    static bool score_##strict_name(bool host, bool (*call) params, EXPAND_MPA_ARGS params)

static int upward(bool force)
{
    if (!force) return -1;
    int previous = fegetround();
    assert(previous >= 0 && !fesetround(FE_UPWARD));
    return previous;
}

static void restore(int previous)
{
    if (previous >= 0) assert(!fesetround(previous));
}

PROFILED(vive_mp3_requant_float, vive_mp3_requant_host,
    (const uint8_t *quant, size_t nq, const uint8_t *exp, size_t ne,
     const uint8_t *small, size_t ns, const uint8_t *shifts, size_t nshift,
     const uint8_t *mant, size_t nm, uint8_t *scratch, size_t nwork, uint8_t *out, size_t no,
     uint64_t pairs, uint64_t endian, uint64_t *count),
    (quant, nq, exp, ne, small, ns, shifts, nshift, mant, nm, scratch, nwork, out, no, pairs, endian, count))
{
    bool force = active && !host && !denied[2] && getenv("VIVE_FLOAT_REFUSE");
    uint8_t saved[2304];
    if (force) {
        assert(no == sizeof(saved));
        memcpy(saved, out, no);
        *count = 107;
    }
    int previous = upward(force);
    bool ok = call(quant, nq, exp, ne, small, ns, shifts, nshift, mant, nm, scratch, nwork,
                   out, no, pairs, endian, count);
    restore(previous);
    if (active && !ok) {
        assert(force && *count == 107 && !memcmp(saved, out, no));
        strict_declines[RQ]++;
        denied[2]++;
    } else if (active) {
        assert(*count == 576);
        requant_calls++;
        ambient_calls[RQ] += host;
        for (size_t i = 0; i < nq; i += 2) {
            int sample = (int16_t)(quant[i] | (unsigned)quant[i + 1] << 8);
            positive_escapes += sample >= 15;
            negative_escapes += sample <= -15;
        }
    }
    return ok;
}

PROFILED(vive_mp3_stereo_registered, vive_mp3_stereo_host,
    (uint8_t *left, size_t nl, uint8_t *right, size_t nr, const uint8_t *factors, size_t ns,
     const uint8_t *table, size_t nt, uint64_t rate, uint64_t block, uint64_t mixed, uint64_t lsf,
     uint64_t compress, uint64_t mode, uint64_t big, uint64_t order, uint64_t *lines),
    (left, nl, right, nr, factors, ns, table, nt, rate, block, mixed, lsf, compress, mode, big, order, lines))
{
    bool force = active && !host && mode && !stereo_refused && getenv("VIVE_FLOAT_REFUSE");
    uint8_t saved_left[2304], saved_right[2304];
    if (force) {
        assert(nl == sizeof(saved_left) && nr == sizeof(saved_right));
        memcpy(saved_left, left, nl);
        memcpy(saved_right, right, nr);
        *lines = 107;
    }
    int previous = upward(force);
    bool ok = call(left, nl, right, nr, factors, ns, table, nt, rate, block, mixed, lsf, compress, mode,
                   big, order, lines);
    restore(previous);
    if (force && !ok) {
        assert(*lines == 107 && !memcmp(saved_left, left, nl) && !memcmp(saved_right, right, nr));
        strict_declines[STEREO]++;
        stereo_refused++;
    } else if (active) {
        assert(ok && *lines <= 576);
        stereo_calls++;
        intensity_lines += *lines;
        ambient_calls[STEREO] += host;
    }
    return ok;
}

PROFILED(vive_mp3_antialias_float, vive_mp3_antialias_host,
    (uint8_t *plane, size_t len, uint8_t *scratch, size_t capacity,
     uint64_t block, uint64_t mixed, uint64_t big, uint64_t *count),
    (plane, len, scratch, capacity, block, mixed, big, count))
{
    bool force = active && !host && !denied[0] && (block != 2 || mixed) && getenv("VIVE_FLOAT_REFUSE");
    uint8_t saved[2304];
    if (force) {
        assert(len == sizeof(saved));
        memcpy(saved, plane, len);
        *count = 107;
    }
    int previous = upward(force);
    bool ok = call(plane, len, scratch, capacity, block, mixed, big, count);
    restore(previous);
    if (force) {
        assert(!ok && *count == 107 && !memcmp(saved, plane, len));
        strict_declines[AA]++;
        denied[0]++;
    } else if (active) {
        assert(ok && (*count == 0 || *count == 1 || *count == 31));
        alias_calls[*count == 0 ? 0 : *count == 1 ? 1 : 2]++;
        ambient_calls[AA] += host;
    }
    return ok;
}

PROFILED(vive_mp3_imdct_float, vive_mp3_imdct_host,
    (uint8_t *in, size_t n, uint8_t *overlap, size_t nh, uint8_t *out, size_t no,
     const uint8_t *windows, size_t nw, uint8_t *scratch, size_t ns,
     uint64_t block, uint64_t mixed, uint64_t big, uint64_t packed, uint64_t fused, uint64_t *bands),
    (in, n, overlap, nh, out, no, windows, nw, scratch, ns, block, mixed, big, packed, fused, bands))
{
    bool force = active && !host && !hybrid_refused && getenv("VIVE_FLOAT_REFUSE");
    bool can_refuse = active && !host && (force || packed == 2 || packed == 3);
    uint8_t saved_in[2304], saved_history[2304], saved_out[2304];
    if (can_refuse) {
        assert(n == sizeof(saved_in) && nh == sizeof(saved_history) && no == sizeof(saved_out));
        memcpy(saved_in, in, n);
        memcpy(saved_history, overlap, nh);
        memcpy(saved_out, out, no);
        *bands = 107;
    }
    int previous = upward(force);
    bool ok = call(in, n, overlap, nh, out, no, windows, nw, scratch, ns,
                   block, mixed, big, packed, fused, bands);
    restore(previous);
    if (active && !ok) {
        assert(can_refuse && *bands == 107 && !memcmp(saved_in, in, n) &&
               !memcmp(saved_history, overlap, nh) && !memcmp(saved_out, out, no));
        strict_declines[HYBRID]++;
        hybrid_refused += force;
    } else if (active) {
        assert(!force && *bands <= 32 && packed <= 3);
        hybrid_calls[packed != 0]++;
        ambient_calls[HYBRID] += host;
    }
    return ok;
}

PROFILED(vive_mp3_dct32_float, vive_mp3_dct32_host,
    (const uint8_t *src, size_t ns, uint8_t *dst, size_t nd, uint8_t *scratch, size_t nt,
     uint64_t profile, uint64_t *count), (src, ns, dst, nd, scratch, nt, profile, count))
{
    bool force = active && !host && !dct_refused && getenv("VIVE_FLOAT_REFUSE");
    if (force) {
        memset(dst, 0x5c, nd);
        *count = 107;
    }
    int previous = upward(force);
    bool ok = call(src, ns, dst, nd, scratch, nt, profile, count);
    restore(previous);
    if (force) {
        assert(!ok && *count == 107);
        for (size_t i = 0; i < nd; i++) assert(dst[i] == 0x5c);
        strict_declines[DCT]++;
        dct_refused++;
    } else if (active) {
        assert(ok && profile <= 4 && *count == 32);
        dct_calls[profile >= 3 ? 0 : profile]++;
        ambient_calls[DCT] += host;
    }
    return ok;
}

PROFILED(vive_mp3_float_window, vive_mp3_float_window_host,
    (const uint8_t *hist, size_t nh, const uint8_t *dct, size_t nd, const uint8_t *window, size_t nw,
     uint8_t *out, size_t no, uint64_t order, uint64_t dither, uint64_t *count),
    (hist, nh, dct, nd, window, nw, out, no, order, dither, count))
{
    bool force = active && !host && !denied[1] && getenv("VIVE_FLOAT_REFUSE");
    if (force) {
        memset(out, 0x5c, no);
        *count = 107;
    }
    int previous = upward(force);
    bool ok = call(hist, nh, dct, nd, window, nw, out, no, order, dither, count);
    restore(previous);
    if (force) {
        assert(!ok && *count == 107);
        for (size_t i = 0; i < no; i++) assert(out[i] == 0x5c);
        strict_declines[WINDOW]++;
        denied[1]++;
    } else if (active) {
        unsigned path = order & 7;
        assert(ok && path <= 6 && *count == 32);
        window_calls[path == 4 ? 1 : path >= 3 ? 0 : path]++;
        ambient_calls[WINDOW] += host;
    }
    return ok;
}
#endif
