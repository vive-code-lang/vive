/* SPDX-License-Identifier: LGPL-2.1-or-later
 * dsd2pcm, copyright 2009, 2011 Sebastian Gesemann; FFmpeg, copyright 2014 Peter Ross. */
#include "dsd_checked.h"
#include "libavutil/avassert.h"
#include "libavutil/macros.h"

static uint8_t dsd_msb_tables[6*256*8], dsd_lsb_tables[6*256*8];

static av_cold void dsd_make_tables(void)
{
    bool ok = vive_dsd_fir_tables(dsd_msb_tables,sizeof(dsd_msb_tables),dsd_lsb_tables,sizeof(dsd_lsb_tables));
    av_assert0(ok);
}
av_cold void ff_init_dsd_data(void)
{
    static AVOnce once = AV_ONCE_INIT;
    ff_thread_once(&once,dsd_make_tables);
}
void ff_dsd2pcm_translate(DSDContext *s, size_t samples, int lsbf, const uint8_t *src,
                          ptrdiff_t src_stride, float *dst, ptrdiff_t dst_stride)
{
    /* Express signed strides as indices in positive-extent views, preserving
     * valid reversed/zero strides as well as DST's overlapping input/output. */
    size_t source_offset = samples && src_stride < 0 ? (samples-1) * (size_t)-src_stride : 0;
    ptrdiff_t dst_step = dst_stride * (ptrdiff_t)sizeof(float);
    size_t out_offset = samples && dst_step < 0 ? (samples-1) * (size_t)-dst_step : 0;
    size_t source_bytes = !samples ? 0 : 1 + (samples-1) * (src_stride < 0 ? -src_stride : src_stride);
    size_t output_bytes = !samples ? 0 : sizeof(float) + (samples-1) * (dst_step < 0 ? -dst_step : dst_step);
    uint64_t next;
    const uint8_t *input = source_offset ? src-source_offset : src;
    uint8_t *output = out_offset ? (uint8_t *)dst-out_offset : (uint8_t *)dst;
    const uint8_t *table = lsbf ? dsd_lsb_tables : dsd_msb_tables;
    uintptr_t ib = (uintptr_t)input, ob = (uintptr_t)output;
    bool ok;
    if (samples && ib < ob + output_bytes && ob < ib + source_bytes) {
        uint8_t *storage = ib < ob ? (uint8_t *)input : output;
        size_t read = ib - (uintptr_t)storage, write = ob - (uintptr_t)storage;
        size_t size = FFMAX(read+source_bytes,write+output_bytes);
        ok = vive_dsd_in_place(table,sizeof(dsd_msb_tables),s->buf,sizeof(s->buf),storage,size,s->pos,
                               read+source_offset,(uint64_t)src_stride,write+out_offset,(uint64_t)dst_step,
                               samples,HAVE_BIGENDIAN,&next);
    } else {
        ok = vive_dsd_translate(table,sizeof(dsd_msb_tables),input,source_bytes,s->buf,sizeof(s->buf),
                                output,output_bytes,s->pos,source_offset,(uint64_t)src_stride,
                                out_offset,(uint64_t)dst_step,samples,HAVE_BIGENDIAN,&next);
    }
    av_assert0(ok);
    s->pos = next;
}
