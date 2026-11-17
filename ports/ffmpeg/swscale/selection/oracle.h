/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/mem.h"
#include "swscale_routes.h"

static int unchanged_sws_callback(SwsInternal *c, const uint8_t *const src[], const int ss[],
                                  int y, int h, uint8_t *const dst[], const int ds[])
{
    return h;
}

int sws_selection_observe(SwsInternal *c);
int sws_selection_observe(SwsInternal *c)
{
    static SwsFunc *extra;
    static int count;
    c->convert_unscaled = unchanged_sws_callback;
    c->dst_slice_align = 1;
    ff_get_unscaled_swscale(c);
    if (!c->convert_unscaled) return 0;
    if (c->convert_unscaled == unchanged_sws_callback) return 1;
#if VIVE_TEST_COMPONENT_GROUP
    /* The separately enabled component provider shares one actual callback
     * across these equivalent byte-lane families. Compare that class when
     * it is present, and the individual callback identities otherwise. */
    enum AVPixelFormat f = c->opts.src_format;
    int byte = f == AV_PIX_FMT_RGB24 || f == AV_PIX_FMT_BGR24 || f == AV_PIX_FMT_BGRA ||
               f == AV_PIX_FMT_RGBA || f == AV_PIX_FMT_ARGB || f == AV_PIX_FMT_ABGR;
    SwsFunc call = c->convert_unscaled;
    if (call == planarToNv12Wrapper || call == nv12ToPlanarWrapper ||
        call == planarToNv24Wrapper || call == nv24ToPlanarWrapper ||
        call == planarRgbToRgbWrapper || call == planarRgbaToRgbWrapper ||
        (byte && (call == rgbToPlanarRgbWrapper || call == rgbToPlanarRgbaWrapper)))
        return 90;
#if CONFIG_LIBVIVE_SWSCALE
    if (call == vive_unscaled_components) return 90;
#endif
#endif
    const SwsFunc portable[] = {
#define VIVE_TEST_ROW(name, fn) fn,
        VIVE_SWS_ROUTES(VIVE_TEST_ROW)
#undef VIVE_TEST_ROW
    };
    for (int i = 0; i < FF_ARRAY_ELEMS(portable); i++)
        if (c->convert_unscaled == portable[i]) return i + 2;
    /* Host implementations have different addresses in independent binaries.
     * Record which formats and policies share each actual native callback. */
    for (int i = 0; i < count; i++) if (extra[i] == c->convert_unscaled) return 100 + i;
    extra = av_realloc_array(extra, count + 1, sizeof(*extra));
    if (!extra) abort();
    extra[count] = c->convert_unscaled;
    return 100 + count++;
}
