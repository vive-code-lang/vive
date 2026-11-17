/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/defs.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavformat/avc.h"

int stock_isom_avcc(AVIOContext *, const uint8_t *, int);
int stock_avc_annex(const uint8_t *, uint8_t **, int *);
int stock_avc_sps(H264SPS *, const uint8_t *, int);

static int compare(const uint8_t *src, int len, int kind, int fail)
{
    if (kind == 0) {
        AVIOContext *l = NULL, *r = NULL;
        if (avio_open_dyn_buf(&l) < 0 || avio_open_dyn_buf(&r) < 0)
            return 1;
        if (fail)
            av_max_alloc(1);
        int a = stock_isom_avcc(l, src, len), b = ff_isom_write_avcc(r, src, len);
        av_max_alloc(INT_MAX);
        uint8_t *x = NULL, *y = NULL;
        int n = avio_close_dyn_buf(l, &x), m = avio_close_dyn_buf(r, &y);
        int mismatch = a != b || n != m || (n && memcmp(x, y, n));
        av_free(x);
        av_free(y);
        return mismatch;
    }
    if (kind == 1) {
        int l = len, r = len;
        uint8_t *x = NULL, *y = NULL;
        if (fail)
            av_max_alloc(1);
        int a = stock_avc_annex(src, &x, &l), b = ff_avc_write_annexb_extradata(src, &y, &r);
        av_max_alloc(INT_MAX);
        int mismatch = a != b || l != r || !!x != !!y || (x && memcmp(x, y, l + AV_INPUT_BUFFER_PADDING_SIZE));
        av_free(x);
        av_free(y);
        return mismatch;
    }
    H264SPS l, r;
    memset(&l, 0x5a, sizeof(l));
    memset(&r, 0x5a, sizeof(r));
    if (fail)
        av_max_alloc(1);
    int a = stock_avc_sps(&l, src, len), b = ff_avc_decode_sps(&r, src, len);
    av_max_alloc(INT_MAX);
    int bad = a != b || memcmp(&l, &r, sizeof(l));
    if (bad)
        fprintf(stderr, "SPS statuses %d/%d; fields %u/%u %u/%u %u/%u %u/%u %u/%u %u/%u %u/%u %u/%u; SAR %d:%d/%d:%d\n",
                a,b,l.id,r.id,l.profile_idc,r.profile_idc,l.level_idc,r.level_idc,l.constraint_set_flags,
                r.constraint_set_flags,l.chroma_format_idc,r.chroma_format_idc,l.bit_depth_luma,r.bit_depth_luma,
                l.bit_depth_chroma,r.bit_depth_chroma,l.frame_mbs_only_flag,r.frame_mbs_only_flag,
                l.sar.num,l.sar.den,r.sar.num,r.sar.den);
    return bad;
}

int main(void)
{
    uint8_t head[5];
    unsigned count[3] = {0};
    while (fread(head, 1, 5, stdin) == 5) {
        unsigned len = AV_RB32(head + 1);
        int kind = head[0] & 3;
        uint8_t *s = av_mallocz(len + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!s || kind > 2 || fread(s, 1, len, stdin) != len)
            return 1;
        if (compare(s, len, kind, head[0] >> 7)) {
            fprintf(stderr, "operation %d, input %u, size %u\n", kind, count[kind], len);
            return 1;
        }
        av_free(s);
        count[kind]++;
    }
    if (ferror(stdin))
        return 1;
    printf("%u avcC records, %u Annex B conversions, %u SPS projections matched\n",
           count[0], count[1], count[2]);
    return 0;
}
