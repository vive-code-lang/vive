/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../test_frame.h"
#include "../test_guard.h"
#include "libswscale/swscale.h"
#include <stdio.h>
#include <string.h>

/* Upstream applies slice_y to the submitted RGBA origin a second time.
 * The padded stock image repeats submitted bytes only where that address
 * would leave the bound view. All actually backed bytes stay distinctive. */
int main(int argc, char **argv)
{
    if (argc != 7) return 2;
    int sign = atoi(argv[1]), bottom = atoi(argv[2]), backed = atoi(argv[3]);
    int extra = atoi(argv[4]), accurate = atoi(argv[5]), guarded = atoi(argv[6]);
    enum { w = 32, h = 8, split = 4, sp = 4 * w, yp = w + 8, cp = w + 4 };
    uint8_t storage[24 * sp], luma[h * yp], uv[h / 2 * cp];
    int ss[] = {sign * sp, 0, 0, 0}, ds[] = {sign * yp, -sign * cp, 0, 0};
    int lead = (bottom && sign > 0) || (!bottom && sign < 0);
    int low = sign < 0 ? -(h - 1) * sp : 0;
    if (lead) low -= extra;
    const int n = h * sp + extra;
    uint8_t *s0 = guarded ? sws_test_guarded(n, lead) - low : storage + 12 * sp;
    uint8_t *src[] = {s0, NULL, NULL, NULL};
    uint8_t *dst[] = {luma + (sign < 0 ? (h-1) * yp : 0), uv + (sign > 0 ? (h/2-1) * cp : 0), NULL, NULL};
    memset(luma, 0xd9, sizeof(luma)); memset(uv, 0xd9, sizeof(uv));
    for (int y = 0; y < h; y++)
        for (int x = 0; x < sp; x++) s0[y*ss[0] + x] = (x*41 + y*89 + x*y*7) ^ (x >> 2);
    for (int i = 0; i < split; i++) {
        int preferred = bottom ? -1-i : h+i, submitted = bottom ? split-1-i : split+i;
        for (int x = 0; x < sp; x++) {
            int at = preferred * ss[0] + x, valid = at >= low && at < low + n;
            if (!guarded || valid)
                s0[at] = valid ? (x*29 - i*113 + 97) : s0[submitted*ss[0] + x];
        }
    }
    SwsContext *c = sws_getContext(w,h,AV_PIX_FMT_RGBA,w,h,AV_PIX_FMT_NV12,
                                   SWS_POINT | (accurate ? SWS_ACCURATE_RND : 0),NULL,NULL,NULL);
    if (!c) return 3;
    if (backed) {
        uint8_t *sa[] = {s0+low,NULL,NULL,NULL}, *da[] = {luma,uv,NULL,NULL};
        size_t sn[] = {(size_t)n,0,0,0}, dn[] = {sizeof(luma),sizeof(uv),0,0};
        AVFrame *a = sws_fixture_borrow_frame(AV_PIX_FMT_RGBA,w,h,src,ss,sa,sn);
        AVFrame *b = sws_fixture_borrow_frame(AV_PIX_FMT_NV12,w,h,dst,ds,da,dn);
        if (sws_frame_start(c,b,a) < 0) return 4;
        av_frame_free(&a); av_frame_free(&b);
    }
    for (int i = 0; i < 2; i++) {
        int y = (bottom ? 1-i : i) * split;
        const uint8_t *slice[] = {s0 + y * ss[0], NULL, NULL, NULL};
        int ret = sws_scale(c,slice,ss,y,split,dst,ds);
        if (ret < 0) return 5;
        fwrite(&ret,sizeof(ret),1,stdout);
    }
    fwrite(luma,1,sizeof(luma),stdout);
    fwrite(uv,1,sizeof(uv),stdout);
    sws_freeContext(c);
    return ferror(stdout) != 0;
}
