/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"

typedef struct RiffBitmapOutput {
    AVIOContext *pb;
    AVCodecParameters *par;
} RiffBitmapOutput;

static RiffBitmapOutput *rb_output(uint64_t job) { return (RiffBitmapOutput *)(uintptr_t)job; }

bool ff_vive_rb_put8(uint64_t job, uint64_t value) { avio_w8(rb_output(job)->pb, value); return true; }
bool ff_vive_rb_put16(uint64_t job, uint64_t value) { avio_wl16(rb_output(job)->pb, value); return true; }
bool ff_vive_rb_put32(uint64_t job, uint64_t value) { avio_wl32(rb_output(job)->pb, value); return true; }

bool ff_vive_rb_geometry(uint64_t job, uint64_t *width, uint64_t *height, uint64_t *bits,
                         uint64_t *tag, uint64_t *msrle)
{
    const AVCodecParameters *p = rb_output(job)->par;
    *width = p->width;
    *height = p->height;
    *bits = p->bits_per_coded_sample;
    *tag = p->codec_tag;
    *msrle = p->codec_id == AV_CODEC_ID_MSRLE;
    return true;
}

bool ff_vive_rb_depth(uint64_t job, uint64_t *value)
{
    *value = rb_output(job)->par->bits_per_coded_sample;
    return true;
}

bool ff_vive_rb_extra_size(uint64_t job, uint64_t *size)
{
    *size = rb_output(job)->par->extradata_size;
    return true;
}

bool ff_vive_rb_emit_extra(uint64_t job, uint64_t length)
{
    RiffBitmapOutput *out = rb_output(job);
    avio_write(out->pb, out->par->extradata, length);
    return true;
}

void ff_put_bmp_header(AVIOContext *pb, AVCodecParameters *par, int asf, int ignore, int flipped)
{
    RiffBitmapOutput output = { pb, par };
    if (!vive_riff_bitmap_write((uintptr_t)&output, par->extradata, FFMAX(0, par->extradata_size),
                                par->extradata_size, asf, ignore, flipped, par->format, AV_PIX_FMT_NONE,
                                AV_PIX_FMT_MONOWHITE, AV_PIX_FMT_MONOBLACK, AV_PIX_FMT_PAL8) && !pb->error)
        pb->error = AVERROR_INVALIDDATA;
}

static AVStream *rt_stream(uint64_t stream) { return (AVStream *)(uintptr_t)stream; }

bool ff_vive_rt_audio_duration(uint64_t stream, uint64_t *frames)
{
    *frames = av_get_audio_frame_duration2(rt_stream(stream)->codecpar, 0);
    return true;
}

bool ff_vive_rt_frame_size(uint64_t stream, uint64_t *value)
{
    *value = rt_stream(stream)->codecpar->frame_size;
    return true;
}

bool ff_vive_rt_audio(uint64_t stream, uint64_t *align, uint64_t *rate, uint64_t *bitrate)
{
    const AVCodecParameters *p = rt_stream(stream)->codecpar;
    *align = p->block_align;
    *rate = p->sample_rate;
    *bitrate = p->bit_rate;
    return true;
}

bool ff_vive_rt_media_type(uint64_t stream, uint64_t *value)
{
    *value = rt_stream(stream)->codecpar->codec_type;
    return true;
}

bool ff_vive_rt_time_base(uint64_t stream, uint64_t *num, uint64_t *den)
{
    AVRational b = rt_stream(stream)->time_base;
    *num = b.num;
    *den = b.den;
    return true;
}

bool ff_vive_rt_slot_get(uint64_t slot, uint64_t *value)
{
    *value = *(int *)(uintptr_t)slot;
    return true;
}

bool ff_vive_rt_slot_set(uint64_t slot, uint64_t value)
{
    *(int *)(uintptr_t)slot = value;
    return true;
}

void ff_parse_specific_params(AVStream *st, int *rate, int *size, int *scale)
{
    vive_riff_timing_stream((uintptr_t)st, (uintptr_t)rate, (uintptr_t)size, (uintptr_t)scale,
                            AVMEDIA_TYPE_VIDEO, AVMEDIA_TYPE_DATA, AVMEDIA_TYPE_SUBTITLE);
}
