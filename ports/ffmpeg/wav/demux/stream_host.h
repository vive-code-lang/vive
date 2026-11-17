/* SPDX-License-Identifier: LGPL-2.1-or-later */

bool ff_vive_wd_waveformat(uint64_t ctx, uint64_t io, uint64_t stream, uint64_t size, uint64_t rifx, uint64_t *rc)
{
    *rc = ff_get_wav_header(wd_format(ctx), wd_io(io), wd_stream(stream)->codecpar, size, rifx);
    return true;
}

bool ff_vive_wd_stream_probe(uint64_t stream)
{
    handle_stream_probing(wd_stream(stream));
    return true;
}

bool ff_vive_wd_xma(uint64_t stream)
{
    AVStream *st = wd_stream(stream);
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = AV_CODEC_ID_XMA2;
    ffstream(st)->need_parsing = AVSTREAM_PARSE_FULL_RAW;
    return true;
}

bool ff_vive_wd_set_rate(uint64_t stream, uint64_t rate)
{
    wd_stream(stream)->codecpar->sample_rate = rate;
    return true;
}

bool ff_vive_wd_rate(uint64_t stream, uint64_t *rate)
{
    *rate = wd_stream(stream)->codecpar->sample_rate;
    return true;
}

bool ff_vive_wd_raw(uint64_t stream)
{
    ffstream(wd_stream(stream))->need_parsing = AVSTREAM_PARSE_FULL_RAW;
    return true;
}

bool ff_vive_wd_clock(uint64_t stream, uint64_t bits, uint64_t rate)
{
    avpriv_set_pts_info(wd_stream(stream), bits, 1, rate);
    return true;
}

bool ff_vive_wd_set_duration(uint64_t stream, uint64_t frames)
{
    wd_stream(stream)->duration = frames;
    return true;
}

bool ff_vive_wd_channels(uint64_t stream, uint64_t count)
{
    AVChannelLayout *layout = &wd_stream(stream)->codecpar->ch_layout;
    av_channel_layout_uninit(layout);
    layout->order = AV_CHANNEL_ORDER_UNSPEC;
    layout->nb_channels = count;
    return true;
}

bool ff_vive_wd_get_extra(uint64_t ctx, uint64_t stream, uint64_t io, uint64_t size, uint64_t *rc)
{
    *rc = ff_get_extradata(wd_format(ctx), wd_stream(stream)->codecpar, wd_io(io), size);
    return true;
}

bool ff_vive_wd_video_new(uint64_t ctx, uint64_t wav, uint64_t *stream)
{
    WAVDemuxContext *w = wd_wav(wav);
    AVStream *st;
    w->smv_given_first = 0;
    st = avformat_new_stream(wd_format(ctx), NULL);
    if (st)
        w->vst = st;
    *stream = (uintptr_t)st;
    return true;
}

bool ff_vive_wd_video_type(uint64_t stream)
{
    AVStream *st = wd_stream(stream);
    st->id = 1;
    st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    st->codecpar->codec_id = AV_CODEC_ID_SMVJPEG;
    return true;
}

bool ff_vive_wd_video_width(uint64_t stream, uint64_t value)
{
    wd_stream(stream)->codecpar->width = value;
    return true;
}

bool ff_vive_wd_video_height(uint64_t stream, uint64_t value)
{
    wd_stream(stream)->codecpar->height = value;
    return true;
}

bool ff_vive_wd_video_extra(uint64_t stream, uint64_t size, uint64_t *rc)
{
    *rc = ff_alloc_extradata(wd_stream(stream)->codecpar, size);
    return true;
}

bool ff_vive_wd_video_offset(uint64_t wav, uint64_t offset)
{
    wd_wav(wav)->smv_data_ofs = offset;
    return true;
}

bool ff_vive_wd_video_block(uint64_t wav, uint64_t bytes)
{
    wd_wav(wav)->smv_block_size = bytes;
    return true;
}

bool ff_vive_wd_video_frames(uint64_t wav, uint64_t frames)
{
    wd_wav(wav)->smv_frames_per_jpeg = frames;
    return true;
}

bool ff_vive_wd_video_config(uint64_t stream, uint64_t frames)
{
    AV_WL32(wd_stream(stream)->codecpar->extradata, frames);
    return true;
}

bool ff_vive_wd_geometry(uint64_t stream, uint64_t *codec, uint64_t *channels, uint64_t *bits, uint64_t *block, uint64_t *rate, uint64_t *bitrate)
{
    const AVCodecParameters *p = wd_stream(stream)->codecpar;
    *codec = p->codec_id;
    *channels = p->ch_layout.nb_channels;
    *bits = p->bits_per_coded_sample;
    *block = p->block_align;
    *rate = p->sample_rate;
    *bitrate = p->bit_rate;
    return true;
}

bool ff_vive_wd_codec_ids(uint64_t *g729, uint64_t *s32, uint64_t *s24, uint64_t *xma1, uint64_t *xma2, uint64_t *adpcm)
{
    *g729 = AV_CODEC_ID_G729;
    *s32 = AV_CODEC_ID_PCM_S32LE;
    *s24 = AV_CODEC_ID_PCM_S24LE;
    *xma1 = AV_CODEC_ID_XMA1;
    *xma2 = AV_CODEC_ID_XMA2;
    *adpcm = AV_CODEC_ID_ADPCM_MS;
    return true;
}

bool ff_vive_wd_bits(uint64_t codec, uint64_t exact, uint64_t *bits)
{
    *bits = exact ? av_get_exact_bits_per_sample(codec) : av_get_bits_per_sample(codec);
    return true;
}

bool ff_vive_wd_data_end(uint64_t wav, uint64_t *end)
{
    *end = wd_wav(wav)->data_end;
    return true;
}

bool ff_vive_wd_extra(uint64_t stream, uint64_t *size, uint64_t *first)
{
    const AVCodecParameters *p = wd_stream(stream)->codecpar;
    *size = p->extradata_size;
    *first = p->extradata_size == 2 ? AV_RL16(p->extradata) : 0;
    return true;
}

bool ff_vive_wd_float16(uint64_t stream)
{
    AVCodecParameters *p = wd_stream(stream)->codecpar;
    p->codec_id = AV_CODEC_ID_PCM_F16LE;
    p->bits_per_coded_sample = 16;
    return true;
}

bool ff_vive_wd_float24(uint64_t stream)
{
    wd_stream(stream)->codecpar->codec_id = AV_CODEC_ID_PCM_F24LE;
    return true;
}

bool ff_vive_wd_block(uint64_t stream, uint64_t size)
{
    wd_stream(stream)->codecpar->block_align = size;
    return true;
}

bool ff_vive_wd_spdif(uint64_t ctx, uint64_t wav)
{
    set_spdif(wd_format(ctx), wd_wav(wav));
    return true;
}

bool ff_vive_wd_max_size(uint64_t stream, uint64_t wav)
{
    set_max_size(wd_stream(stream), wd_wav(wav));
    return true;
}
