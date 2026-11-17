/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../test_frame.h"
#include "../test_guard.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"
#include <stdio.h>
#include <string.h>

/* NV12/NV21 accept a single RGB destination row from a complete input.
 * ARM32 also reads and writes the next physical row. */
int main(int argc, char **argv)
{
    if (argc != 7) return 2;
    enum AVPixelFormat from = av_get_pix_fmt(argv[1]), to = av_get_pix_fmt(argv[2]);
    int sign = atoi(argv[3]), backed = atoi(argv[4]), partial = atoi(argv[5]), guarded = atoi(argv[6]);
    enum { w = 32, pitch = 64, op = 4 * w + 16 };
    uint8_t src_mem[5 * pitch], chroma[2][w], dest[3 * op + 16];
    uint8_t *d[] = {dest + (sign < 0 ? 2 * op : 0), NULL, NULL, NULL};
    int ss[] = {sign * pitch, w, w, 0}, ds[] = {sign * op, 0, 0, 0};
    size_t n = partial ? 2 * pitch + partial : pitch + w;
    int low = sign > 0 ? 0 : w - (int)n;
    uint8_t *src0 = guarded ? sws_test_guarded(n, sign < 0) - low : src_mem + 2 * pitch;
    uint8_t *s[] = {src0, chroma[0], chroma[1], NULL};
    if (av_pix_fmt_count_planes(from) == 2) s[2] = NULL;
    memset(dest, 0xd9, sizeof(dest));
    for (int x = 0; x < w; x++) {
        src0[x] = x * 53 + 29;
        src0[ss[0] + x] = x * 131 + 167;
        chroma[0][x] = x * 91 + 3;
        chroma[1][x] = x * 13 + 191;
        int valid = sign > 0 ? x < partial : x >= w - partial;
        if (!guarded || valid) src0[2 * ss[0] + x] = x * 147 + 37;
    }
    SwsContext *c = sws_getContext(w, 2, from, w, 2, to, SWS_POINT, NULL, NULL, NULL);
    if (!c) return 3;
    int result;
    if (backed) {
        uint8_t *sa[] = {src0 + low, chroma[0], chroma[1], NULL}, *da[] = {dest, NULL, NULL, NULL};
        size_t sn[] = {n, w, s[2] ? w : 0, 0}, dn[] = {sizeof(dest), 0, 0, 0};
        AVFrame *a = sws_fixture_borrow_frame(from, w, 2, s, ss, sa, sn);
        AVFrame *b = sws_fixture_borrow_frame(to, w, 2, d, ds, da, dn);
        if (sws_frame_start(c, b, a) < 0 || sws_send_slice(c, 0, 2) < 0) return 4;
        av_frame_free(&a); av_frame_free(&b);
        result = sws_receive_slice(c, 1, 1);
    } else {
        result = sws_scale(c, (const uint8_t *const *)s, ss, 0, 2, d, ds);
    }
    if (result < 0) return 5;
    /* The stock control computed a whole second row. Its absent pixels must
     * leave the initial destination unchanged in the bounded implementation. */
    if (!guarded && backed)
        for (int x = 0; x < w; x++)
            if (sign > 0 ? x >= partial : x < w - partial)
                memset(d[0] + 2 * ds[0] + 4 * x, 0xd9, 4);
    fwrite(&result, sizeof(result), 1, stdout);
    fwrite(dest, 1, sizeof(dest), stdout);
    sws_freeContext(c);
    return ferror(stdout) != 0;
}
