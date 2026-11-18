/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "timing_abi.h"

static int timing_fields(const FFStream *st)
{
    return st->codec_desc && (st->codec_desc->props & AV_CODEC_PROP_FIELDS);
}

AVRational av_guess_sample_aspect_ratio(AVFormatContext *format, AVStream *stream, AVFrame *frame)
{
    const AVRational absent = { 0, 1 };
    const AVRational sr = stream ? stream->sample_aspect_ratio : absent;
    const AVRational cr = stream && stream->codecpar ? stream->codecpar->sample_aspect_ratio : absent;
    const AVRational fr = frame ? frame->sample_aspect_ratio : absent;
    uint64_t n, d;
    vive_format_timing_aspect(sr.num, sr.den, cr.num, cr.den, !!frame, fr.num, fr.den, &n, &d);
    return (AVRational){ n, d };
}

AVRational av_guess_frame_rate(AVFormatContext *format, AVStream *st, AVFrame *frame)
{
    const FFStream *sti = cffstream(st);
    const AVRational fr = sti->avctx ? sti->avctx->framerate : (AVRational){ 0, 0 };
    uint64_t n, d;
    vive_format_timing_rate(st->r_frame_rate.num, st->r_frame_rate.den,
                            st->avg_frame_rate.num, st->avg_frame_rate.den,
                            timing_fields(sti), fr.num, fr.den, &n, &d);
    return (AVRational){ n, d };
}

#if FF_API_INTERNAL_TIMING
int avformat_transfer_internal_stream_timing_info(const AVOutputFormat *ofmt, AVStream *ost,
                                                  const AVStream *ist, enum AVTimebaseSource copy_tb)
{
    const FFStream *sti = cffstream(ist);
    const AVRational fr = sti->avctx ? sti->avctx->framerate : (AVRational){ 0, 0 };
    uint64_t n, d;
    vive_format_timing_transfer((const uint8_t *)ofmt->name, strlen(ofmt->name), ofmt->flags,
                                copy_tb, FF_API_R_FRAME_RATE, ist->r_frame_rate.num, ist->r_frame_rate.den,
                                ist->avg_frame_rate.num, ist->avg_frame_rate.den, ist->time_base.num,
                                ist->time_base.den, timing_fields(sti), fr.num, fr.den,
                                ist->codecpar->codec_type == AVMEDIA_TYPE_AUDIO, ost->codecpar->codec_tag,
                                &n, &d);
    ffstream(ost)->transferred_mux_tb = (AVRational){ n, d };
    return 0;
}

AVRational av_stream_get_codec_timebase(const AVStream *st)
{
    const FFStream *sti = cffstream(st);
    const AVRational current = sti->avctx ? sti->avctx->time_base : (AVRational){ 0, 0 };
    const AVRational transferred = sti->transferred_mux_tb;
    uint64_t n, d;
    vive_format_timing_codec_timebase(!!sti->avctx, current.num, current.den,
                                      transferred.num, transferred.den, &n, &d);
    return (AVRational){ n, d };
}
#endif

bool ff_vive_format_time_factor(uint64_t ctx, uint64_t factor)
{
    const AVStream *st = (const AVStream *)(uintptr_t)ctx;
    av_log(NULL, AV_LOG_DEBUG, "st:%d removing common factor %d from timebase\n", st->index, (int)factor);
    return true;
}

bool ff_vive_format_time_approximate(uint64_t ctx)
{
    const AVStream *st = (const AVStream *)(uintptr_t)ctx;
    av_log(NULL, AV_LOG_WARNING, "st:%d has too large timebase, reducing\n", st->index);
    return true;
}

bool ff_vive_format_time_invalid(uint64_t ctx, uint64_t n, uint64_t d)
{
    const AVStream *st = (const AVStream *)(uintptr_t)ctx;
    av_log(NULL, AV_LOG_ERROR, "Ignoring attempt to set invalid timebase %d/%d for st:%d\n",
           (int)n, (int)d, st->index);
    return true;
}

bool ff_vive_format_time_install(uint64_t ctx, uint64_t wrap, uint64_t n, uint64_t d)
{
    AVStream *st = (AVStream *)(uintptr_t)ctx;
    st->time_base = (AVRational){ n, d };
    if (ffstream(st)->avctx)
        ffstream(st)->avctx->pkt_timebase = st->time_base;
    st->pts_wrap_bits = wrap;
    return true;
}

void avpriv_set_pts_info(AVStream *st, int wrap, unsigned n, unsigned d)
{
    vive_format_timing_set_pts((uintptr_t)st, wrap, n, d);
}
