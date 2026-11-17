/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "codecinfo_abi.h"

static int has_decode_delay_been_guessed(AVStream *);

typedef struct DemuxDecoderOptions {
    AVDictionary **options;
    AVDictionary *temporary;
    AVSubtitle subtitle;
} DemuxDecoderOptions;

static AVStream *ci_st(uint64_t stream) { return (AVStream *)(uintptr_t)stream; }
static FFStream *ci_stream(uint64_t stream) { return ffstream(ci_st(stream)); }
static AVCodecContext *ci_ctx(uint64_t stream) { return ci_stream(stream)->avctx; }
static DemuxDecoderOptions *ci_job(uint64_t job) { return (DemuxDecoderOptions *)(uintptr_t)job; }

static AVDictionary **ci_opts(DemuxDecoderOptions *d)
{
    return d->options ? d->options : &d->temporary;
}

bool ff_vive_ci_codec(uint64_t stream, uint64_t *id, uint64_t *kind)
{
    AVCodecContext *avctx = ci_ctx(stream);
    *id = avctx->codec_id;
    *kind = avctx->codec_type;
    return true;
}

bool ff_vive_ci_audio(uint64_t stream, uint64_t *frame, uint64_t *fmt, uint64_t *hz, uint64_t *channels)
{
    AVCodecContext *avctx = ci_ctx(stream);
    *frame = avctx->frame_size;
    *fmt = avctx->sample_fmt;
    *hz = avctx->sample_rate;
    *channels = avctx->ch_layout.nb_channels;
    return true;
}

bool ff_vive_ci_video(uint64_t stream, uint64_t *width, uint64_t *fmt, uint64_t *sar, uint64_t *par_sar)
{
    AVStream *st = ci_st(stream);
    AVCodecContext *avctx = ffstream(st)->avctx;
    *width = avctx->width;
    *fmt = avctx->pix_fmt;
    *sar = st->sample_aspect_ratio.num;
    *par_sar = st->codecpar->sample_aspect_ratio.num;
    return true;
}

bool ff_vive_ci_info(uint64_t stream, uint64_t *found, uint64_t *decoded, uint64_t *frames)
{
    FFStream *sti = ci_stream(stream);
    *found = sti->info->found_decoder;
    *decoded = sti->nb_decoded_frames;
    *frames = sti->codec_info_nb_frames;
    return true;
}

bool ff_vive_ci_par_id(uint64_t stream, uint64_t *id)
{
    *id = ci_st(stream)->codecpar->codec_id;
    return true;
}

bool ff_vive_ci_found(uint64_t stream, uint64_t found)
{
    ci_stream(stream)->info->found_decoder = found;
    return true;
}

bool ff_vive_ci_allocate(uint64_t *frame)
{
    *frame = (uintptr_t)av_frame_alloc();
    return true;
}

bool ff_vive_ci_free(uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_frame_free(&f);
    return true;
}

bool ff_vive_ci_packet(uint64_t packet, uint64_t *size, uint64_t *data)
{
    const AVPacket *pkt = (const AVPacket *)(uintptr_t)packet;
    *size = pkt->size;
    *data = (uintptr_t)pkt->data;
    return true;
}

bool ff_vive_ci_whitelist(uint64_t context, uint64_t *ptr)
{
    *ptr = (uintptr_t)((AVFormatContext *)(uintptr_t)context)->codec_whitelist;
    return true;
}

bool ff_vive_ci_option(uint64_t job, uint64_t key, uint64_t whitelist)
{
    static const char *const keys[] = { "threads", "lowres", "codec_whitelist" };
    const char *value = key == 0 ? "1" : key == 1 ? "0" : (const char *)(uintptr_t)whitelist;
    av_dict_set(ci_opts(ci_job(job)), keys[key], value, 0);
    return true;
}

bool ff_vive_ci_open(uint64_t job, uint64_t stream, uint64_t codec, uint64_t *status)
{
    *status = avcodec_open2(ci_ctx(stream), (const AVCodec *)(uintptr_t)codec, ci_opts(ci_job(job)));
    return true;
}

bool ff_vive_ci_options(uint64_t job)
{
    DemuxDecoderOptions *d = ci_job(job);
    if (!d->options)
        av_dict_free(&d->temporary);
    return true;
}

bool ff_vive_ci_skip_cap(uint64_t stream, uint64_t *yes)
{
    *yes = avpriv_codec_get_cap_skip_frame_fill_param(ci_ctx(stream)->codec);
    return true;
}

bool ff_vive_ci_skip(uint64_t stream, uint64_t *previous)
{
    *previous = ci_ctx(stream)->skip_frame;
    return true;
}

bool ff_vive_ci_skipping(uint64_t stream, uint64_t value)
{
    ci_ctx(stream)->skip_frame = value;
    return true;
}

bool ff_vive_ci_delay(uint64_t stream, uint64_t *known)
{
    *known = has_decode_delay_been_guessed(ci_st(stream));
    return true;
}

bool ff_vive_ci_channel_conf(uint64_t stream, uint64_t *caps)
{
    *caps = ci_ctx(stream)->codec->capabilities;
    return true;
}

bool ff_vive_ci_send(uint64_t stream, uint64_t packet, uint64_t *status)
{
    *status = avcodec_send_packet(ci_ctx(stream), (const AVPacket *)(uintptr_t)packet);
    return true;
}

bool ff_vive_ci_receive(uint64_t stream, uint64_t frame, uint64_t *status)
{
    *status = avcodec_receive_frame(ci_ctx(stream), (AVFrame *)(uintptr_t)frame);
    return true;
}

bool ff_vive_ci_subtitle(uint64_t job, uint64_t stream, uint64_t packet, uint64_t *status, uint64_t *got)
{
    int picture = 0;
    *status = avcodec_decode_subtitle2(ci_ctx(stream), &ci_job(job)->subtitle, &picture, (const AVPacket *)(uintptr_t)packet);
    *got = picture;
    return true;
}

bool ff_vive_ci_subtitle_free(uint64_t job)
{
    avsubtitle_free(&ci_job(job)->subtitle);
    return true;
}

bool ff_vive_ci_decoded(uint64_t stream)
{
    ci_stream(stream)->nb_decoded_frames++;
    return true;
}

static int has_codec_parameters(const AVStream *st, const char **errmsg)
{
    static const char *const messages[] = {
        NULL, "unknown codec", "unspecified frame size", "unspecified sample format",
        "unspecified sample rate", "unspecified number of channels", "no decodable DTS frames",
        "unspecified size", "unspecified pixel format", "no frame in rv30/40 and no sar",
    };
    uint64_t reason;
    bool ok = vive_demux_codec_reason((uintptr_t)st, &reason);
    av_assert0(ok);
    if (reason && errmsg)
        *errmsg = messages[reason];
    return !reason;
}

