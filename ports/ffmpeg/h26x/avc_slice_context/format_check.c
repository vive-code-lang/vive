/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "config_components.h"
#include "libavutil/avassert.h"
#include "libavcodec/h264dec.h"
#include "vive_avc_slice_context.h"
#include <stdio.h>

typedef struct Offer {
    int n;
    enum AVPixelFormat choices[11];
} Offer;

static Offer offer;

static int capture_format(AVCodecContext *c, const enum AVPixelFormat *formats)
{
    while (*formats != AV_PIX_FMT_NONE)
        offer.choices[offer.n++] = *formats++;
    return c->opaque ? AV_PIX_FMT_NONE : offer.choices[offer.n - 1];
}

#define ff_get_format capture_format
/* PINNED_WORKERS */
#include "avc_slice_formats_adapter.h"
#undef ff_get_format

static H264Context h;
static AVCodecContext c;
static SPS sps;

static unsigned check_formats(void)
{
    static const int depths[] = {7, 8, 9, 10, 11, 12, 13, 14};
    unsigned cases = 0;
    for (unsigned mask = 0; mask < 256; mask++) {
        unsigned caps = (mask & 1) | ((mask & 2) ? 6 : 0) | ((mask & ~3U) << 1);
        for (int d = 0; d < FF_ARRAY_ELEMS(depths); d++) {
            sps.bit_depth_luma = depths[d];
            for (int variant = 0; variant < 32; variant++) {
                int force = variant >> 4;
                sps.chroma_format_idc = variant & 3;
                c.colorspace = variant & 4 ? AVCOL_SPC_RGB : AVCOL_SPC_BT709;
                c.color_range = variant & 8 ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
                for (size_t pix = 0; pix <= FF_ARRAY_ELEMS(avc_formats); pix++) {
                    c.pix_fmt = pix == FF_ARRAY_ELEMS(avc_formats) ? AV_PIX_FMT_GRAY8 : avc_formats[pix];
                    c.opaque = pix & 1 ? &c : NULL;
                    offer = (Offer){0};
                    int want = stock_format(&h, force, caps);
                    Offer stock = offer;
                    offer = (Offer){0};
                    int got = avc_pixel_format(&h, force, caps);
                    if (want != got || memcmp(&stock, &offer, sizeof(stock))) {
                        fprintf(stderr, "format mismatch depth=%d mask=%u variant=%d current=%d\n",
                                depths[d], mask, variant, c.pix_fmt);
                        exit(1);
                    }
                    cases++;
                }
            }
        }
    }
    return cases;
}

static unsigned check_dimensions(void)
{
    unsigned cases = 0;
    for (unsigned bits = 0; bits < 65536; bits++) {
        h.width = 128 + 16 * (bits & 1);
        h.height = 96 + 16 * (bits >> 1 & 1);
        sps.crop_left = bits >> 2 & 3;
        sps.crop_right = bits >> 4 & 7;
        sps.crop_top = bits >> 7 & 3;
        sps.crop_bottom = bits >> 9 & 7;
        int w = (int[]){ -1, 0, h.width-17, h.width-5, h.width-4, h.width-3, h.width, h.width+2 }[bits >> 12 & 7];
        int v = bits & 32768 ? h.height-6 : h.height;
        h.width_from_caller = w;
        h.height_from_caller = v;
        stock_dimensions(&h);
#define DIMENSIONS h.width_from_caller, h.height_from_caller, c.width, c.height, c.coded_width, c.coded_height, \
                   h.crop_left, h.crop_right, h.crop_top, h.crop_bottom
        int want[] = { DIMENSIONS };
        h.width_from_caller = w;
        h.height_from_caller = v;
        init_dimensions(&h);
        int got[] = { DIMENSIONS };
#undef DIMENSIONS
        if (memcmp(want, got, sizeof(got))) {
            fprintf(stderr, "dimensions mismatch %u\n", bits);
            exit(1);
        }
        cases++;
    }
    return cases;
}

int main(void)
{
    h.avctx = &c;
    h.ps.sps = &sps;
    av_log_set_level(AV_LOG_QUIET);
    unsigned formats = check_formats(), dims = check_dimensions();
    printf("%u format negotiations and %u crop geometries matched stock\n", formats, dims);
    return 0;
}
