/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../test_frame.h"
#include "../test_guard.h"
#include "libavutil/cpu.h"
#include "libswscale/swscale.h"
#include <stdio.h>
#include <string.h>

static void bind_frames(SwsContext *c, enum AVPixelFormat fmt, int w, int h,
                        uint8_t *s[], const int ss[], uint8_t *sa[], const size_t sn[],
                        uint8_t *d[], const int ds[], uint8_t *da[], const size_t dn[])
{
    AVFrame *source = sws_fixture_borrow_frame(fmt, w, h, s, ss, sa, sn);
    AVFrame *dest = sws_fixture_borrow_frame(AV_PIX_FMT_YUV420P, w, h, d, ds, da, dn);
    if (sws_frame_start(c, dest, source) < 0) exit(3);
    av_frame_free(&source);
    av_frame_free(&dest);
}

static void aliases(enum AVPixelFormat fmt, int w, int flip, int layout, int backed)
{
    enum { h = 8, n = 4096, pitch = 87 };
    uint8_t arena[n], luma[2][h * 40];
    for (int i = 0; i < n; i++) arena[i] = (i * 37 + (i % 17) * 211) ^ (i >> 2);
    memset(luma, 0x9a, sizeof(luma));
    int ss[] = {40, flip & 1 ? -pitch : pitch, 0, 0};
    int ds[] = {40, flip & 2 ? -63 : 63, flip & 4 ? -59 : 59, 0};
    int abase[] = {769, 761, 854, 2304, 795}, bbase[] = {1920, 798, 767, 2309, 795};
    uint8_t *s[] = {luma[0], arena + 768 + (ss[1] < 0 ? (h - 1) * pitch : 0), NULL, NULL};
    uint8_t *d[] = {luma[1], arena + abase[layout] + (ds[1] < 0 ? -3 * ds[1] : 0),
                    arena + bbase[layout] + (ds[2] < 0 ? -3 * ds[2] : 0), NULL};
    uint8_t *sa[] = {luma[0], arena, NULL, NULL}, *da[] = {luma[1], arena, arena, NULL};
    size_t sn[] = {sizeof(luma[0]), n, 0, 0}, dn[] = {sizeof(luma[1]), n, n, 0};
    SwsContext *c = sws_getContext(w, h, fmt, w, h, AV_PIX_FMT_YUV420P, SWS_POINT, NULL, NULL, NULL);
    if (!c) exit(3);
    if (backed) bind_frames(c, fmt, w, h, s, ss, sa, sn, d, ds, da, dn);
    int rows = sws_scale(c, (const uint8_t *const *)s, ss, 0, h, d, ds);
    if (rows != h) exit(4);
    fwrite(arena, 1, n, stdout);
    sws_freeContext(c);
}

/* A padded stock control repeats each unavailable tap. Its output is the
 * byte oracle even when stock's original native access faults on the guard. */
static void boundary(enum AVPixelFormat fmt, int target, int sign, int backed, int extra, int guard)
{
    enum { w = 16, h = 2, sp = 64, cw = w / 2, active = 2 * w };
    uint8_t luma[2][128] = {{0}}, input[512], outputs[2][128], reference[2 * sp + active];
    int ss[] = {w, sign * sp, 0, 0}, ds[] = {w, target ? sign * cw : cw, cw, 0};
    uint8_t *s[] = {luma[0], input + 128, NULL, NULL};
    uint8_t *d[] = {luma[1], outputs[0] + 32, outputs[1] + 32, NULL};
    uint8_t *sa[] = {luma[0], input, NULL, NULL}, *da[] = {luma[1], outputs[0], outputs[1], NULL};
    size_t sn[] = {128, sizeof(input), 0, 0}, dn[] = {128, sizeof(outputs[0]), sizeof(outputs[1]), 0};
    memset(input, 0x3d, sizeof(input));
    memset(outputs, 0x87, sizeof(outputs));
    memset(reference, 0x3d, sizeof(reference));
    int start = sign < 0 ? sp : 0;
    for (int x = 0; x < active; x++) {
        int has_tap = !target && backed && (sign > 0 ? x < extra : x >= active - extra);
        for (int row = 0; row < 3; row++)
            input[128 + row * ss[1] + x] = x * 13 + 23;
        reference[start + x] = x * 13 + 23;
        reference[start + ss[1] + x] = has_tap ? x * 41 - 3 : reference[start + x];
    }
    if (target) {
        size_t span = cw + extra;
        uint8_t *base = guard ? sws_test_guarded(span, sign < 0) : outputs[0] + 32;
        memset(base, 0x87, span);
        d[1] = base + (sign < 0 ? extra : 0);
        da[1] = base;
        dn[1] = span;
    } else {
        size_t span = extra ? sp + extra : active;
        ptrdiff_t low = sign < 0 ? (ptrdiff_t)active - span : 0;
        uint8_t *base = guard ? sws_test_guarded(span, sign < 0) : s[1] + low;
        if (guard) memcpy(base, reference + start + low, span);
        else memcpy(s[1] + (sign < 0 ? -sp : 0), reference, sp + active);
        sa[1] = base;
        sn[1] = span;
        s[1] = base - low;
    }
    SwsContext *c = sws_getContext(w, h, fmt, w, h, AV_PIX_FMT_YUV420P, SWS_POINT, NULL, NULL, NULL);
    if (!c) exit(3);
    if (backed) bind_frames(c, fmt, w, h, s, ss, sa, sn, d, ds, da, dn);
    for (int y = 0; y <= target; y++) {
        const uint8_t *slice[] = {s[0] + y * ss[0], s[1] + y * ss[1], NULL, NULL};
        if (sws_scale(c, slice, ss, y, 1, d, ds) != 1) exit(4);
    }
    if (target) {
        fwrite(da[1], 1, dn[1], stdout);
    } else {
        fwrite(d[1], 1, cw, stdout);
        fwrite(d[2], 1, cw, stdout);
    }
    sws_freeContext(c);
}

int main(int argc, char **argv)
{
    if (argc < 3) return 2;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    if (!strcmp(argv[2], "alias")) {
        const int widths[] = {7, 16, 32};
        for (int vu = 0; vu < 2; vu++)
            for (int size = 0; size < 3; size++)
                for (int flip = 0; flip < 8; flip++)
                    for (int layout = 0; layout < 5; layout++)
                        for (int bound = 0; bound < 2; bound++)
                            aliases(vu ? AV_PIX_FMT_NV42 : AV_PIX_FMT_NV24, widths[size], flip, layout, bound);
    } else {
        if (argc != 8) return 2;
        boundary(atoi(argv[3]) ? AV_PIX_FMT_NV42 : AV_PIX_FMT_NV24, !strcmp(argv[2], "target"),
                 atoi(argv[4]), atoi(argv[5]), atoi(argv[6]), atoi(argv[7]));
    }
    return ferror(stdout) != 0;
}
