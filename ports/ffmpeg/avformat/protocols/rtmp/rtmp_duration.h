/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>
static int inject_fake_duration_metadata(RTMPContext *rt)
{
    size_t n=rt->flv_size+55;uint8_t *dst=av_malloc(n);
    if(!dst)return AVERROR(ENOMEM);
    if(!vive_rtmp_duration_tag(rt->flv_data,rt->flv_size,dst,n,av_double2int(rt->duration))){av_free(dst);return AVERROR_BUG;}
    av_free(rt->flv_data);rt->flv_data=dst;rt->flv_size=n;return 0;
}
