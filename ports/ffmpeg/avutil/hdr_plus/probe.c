/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/hdr_dynamic_metadata.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

int stock_hdrplus_from(AVDynamicHDRPlus *, const uint8_t *, size_t);
int stock_hdrplus_to(const AVDynamicHDRPlus *, uint8_t **, size_t *);

static int serialize(const AVDynamicHDRPlus *s)
{
    size_t n = 55, m = 55;
    int er = stock_hdrplus_to(s, NULL, &n);
    int et = av_dynamic_hdr_plus_to_t35(s, NULL, &m);
    if (er != et || n != m || n > AV_HDR_PLUS_MAX_PAYLOAD_SIZE || n == 0)
        return 1;

    uint8_t ref[2][AV_HDR_PLUS_MAX_PAYLOAD_SIZE + 8], got[sizeof(ref[0])];
    for (int f = 0; f < 2; f++) {
        uint8_t *a = ref[f], *b = got;
        memset(a, f ? 0xff : 0, sizeof(got));
        memset(b, f ? 0xff : 0, sizeof(got));
        n = m = sizeof(got);
        er = stock_hdrplus_to(s, &a, &n);
        et = av_dynamic_hdr_plus_to_t35(s, &b, &m);
        if (er != et || n != m || a != ref[f] || b != got || memcmp(a, b, sizeof(got)))
            return 2;
    }
    uint8_t *a = ref[0], *b = got;
    memset(a, 0x5a, sizeof(got));
    memset(b, 0x5a, sizeof(got));
    size_t small_a = n - 1, small_b = m - 1;
    er = stock_hdrplus_to(s, &a, &small_a);
    et = av_dynamic_hdr_plus_to_t35(s, &b, &small_b);
    if (er != et || small_a != small_b || a != ref[0] || b != got || memcmp(a, b, sizeof(got)))
        return 3;
    a = b = NULL;
    av_max_alloc(1);
    er = stock_hdrplus_to(s, &a, &n);
    et = av_dynamic_hdr_plus_to_t35(s, &b, &m);
    av_max_alloc(INT_MAX);
    if (er != et || a || b || n != m)
        return 4;
    er = stock_hdrplus_to(s, &a, &n);
    et = av_dynamic_hdr_plus_to_t35(s, &b, &m);
    if (er || et || !a || !b || n != m)
        return 5;
    /* With tone mapping disabled, the 8.1.1 writer can reserve a longer
     * prefix than it emits. Observe exactly which bytes each caller owns. */
    memset(ref[0], 0, sizeof(got));
    uint8_t *zero = ref[0];
    size_t cap = sizeof(got);
    if (stock_hdrplus_to(s, &zero, &cap) != 0)
        return 6;
    for (size_t i = 0; i < n; i++) {
        if (ref[0][i] == ref[1][i]) {
            if (a[i] != b[i] || a[i] != ref[0][i])
                return 7;
        } else if (b[i] != 0) {
            return 8;
        }
    }
    av_free(a);
    av_free(b);
    return 0;
}

int main(void)
{
    uint8_t head[4], wire[AV_HDR_PLUS_MAX_PAYLOAD_SIZE + 1];
    unsigned cases = 0, accepted = 0;
    while (fread(head, 1, 4, stdin) == 4) {
        unsigned n = AV_RB32(head);
        if (n > sizeof(wire) || fread(wire, 1, n, stdin) != n)
            return 2;
        AVDynamicHDRPlus stock, checked;
        memset(&stock, 0x5a, sizeof(stock));
        memset(&checked, 0x5a, sizeof(checked));
        int a = stock_hdrplus_from(&stock, wire, n);
        int b = av_dynamic_hdr_plus_from_t35(&checked, wire, n);
        if (a != b || memcmp(&stock, &checked, sizeof(stock))) {
            size_t k = 0;
            while (k < sizeof(stock) && ((uint8_t *)&stock)[k] == ((uint8_t *)&checked)[k])
                k++;
            fprintf(stderr, "case %u, length %u, reader %d/%d, first different field byte %zu\n",
                    cases, n, a, b, k);
            return 1;
        }
        if (a == 0) {
            int result = serialize(&stock);
            /* Public callers can provide equivalent or fractional rationals
             * with denominators different from the wire representation. */
            stock.targeted_system_display_maximum_luminance = (AVRational){17, 2};
            for (int w = 0; w < stock.num_windows; w++) {
                AVHDRPlusColorTransformParams *p = &stock.params[w];
                p->maxscl[0] = (AVRational){1, 3};
                p->fraction_bright_pixels = (AVRational){2, 7};
                p->knee_point_x = (AVRational){1, 6};
                p->color_saturation_weight = (AVRational){4, 5};
            }
            if (!result)
                result = serialize(&stock);
            if (result) {
                fprintf(stderr, "case %u, length %u, writer comparison %d\n", cases, n, result);
                return 1;
            }
            accepted++;
        }
        cases++;
    }
    int x = stock_hdrplus_from(NULL, wire, sizeof(wire));
    int y = av_dynamic_hdr_plus_from_t35(NULL, wire, sizeof(wire));
    if (x != y || ferror(stdin) || !accepted)
        return 1;
    printf("%u parser comparisons, %u complete metadata records serialized\n", cases, accepted);
    return 0;
}
