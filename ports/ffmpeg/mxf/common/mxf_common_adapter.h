/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_MXF_COMMON_LOCAL
#include VIVE_MXF_COMMON_LOCAL
#else
#include "mxf_common.h"
#endif

int ff_mxf_decode_pixel_layout(const char layout[16],enum AVPixelFormat *fmt)
{
    uint64_t found,slot;
    const size_t offset=(const uint8_t*)ff_mxf_pixel_layouts[0].data-(const uint8_t*)ff_mxf_pixel_layouts;
    av_assert0(vive_mxf_pixel_layout((const uint8_t*)layout,16,(const uint8_t*)ff_mxf_pixel_layouts,sizeof(ff_mxf_pixel_layouts),
               sizeof(ff_mxf_pixel_layouts[0]),offset,&found,&slot));
    if(!found)return -1;
    *fmt=ff_mxf_pixel_layouts[slot].pix_fmt;
    return 0;
}
int ff_mxf_get_content_package_rate(AVRational tb)
{
    uint64_t out;
    av_assert0(vive_mxf_content_rate(tb.num,tb.den,&out));
    return out;
}
