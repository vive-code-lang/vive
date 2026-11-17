/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "read_abi.h"

typedef struct WaveFormatInput {
    AVFormatContext *format;
    AVIOContext *pb;
    AVCodecParameters *audio;
    ff_asf_guid subformat;
} WaveFormatInput;

static WaveFormatInput *wave_input(uint64_t token) { return (WaveFormatInput *)(uintptr_t)token; }

bool ff_vive_wr_uint(uint64_t job, uint64_t width, uint64_t big, uint64_t *value)
{
    AVIOContext *pb = wave_input(job)->pb;
    if (width == 2)
        *value = big ? avio_rb16(pb) : avio_rl16(pb);
    else
        *value = big ? avio_rb32(pb) : avio_rl32(pb);
    return true;
}

bool ff_vive_wr_skip(uint64_t job, uint64_t count)
{
    avio_skip(wave_input(job)->pb, count);
    return true;
}

bool ff_vive_wr_log(uint64_t job, uint64_t reason, uint64_t field)
{
    WaveFormatInput *in = wave_input(job);
    switch (reason) {
    case 0: avpriv_request_sample(in->format, "wav header size < 14"); break;
    case 1: avpriv_report_missing_feature(in->format, "WAVEFORMATEX support for RIFX files"); break;
    case 2: avpriv_report_missing_feature(in->format, "HEAACWAVEINFO wStructType \"%d\"", (int)field); break;
    case 3: av_log(in->format, AV_LOG_ERROR, "Invalid sample rate: %d\n", (int)field); break;
    case 4: av_log(in->format, AV_LOG_WARNING, "unknown subformat:"FF_PRI_GUID"\n", FF_ARG_GUID(in->subformat)); break;
    }
    return true;
}

bool ff_vive_wr_begin(uint64_t job)
{
    AVCodecParameters *p = wave_input(job)->audio;
    av_channel_layout_uninit(&p->ch_layout);
    p->codec_type = AVMEDIA_TYPE_AUDIO;
    return true;
}

bool ff_vive_wr_hz(uint64_t job, uint64_t rate)
{
    wave_input(job)->audio->sample_rate = rate;
    return true;
}

bool ff_vive_wr_align(uint64_t job, uint64_t alignment)
{
    wave_input(job)->audio->block_align = alignment;
    return true;
}

bool ff_vive_wr_bits(uint64_t job, uint64_t bits)
{
    wave_input(job)->audio->bits_per_coded_sample = bits;
    return true;
}

bool ff_vive_wr_bitrate(uint64_t job, uint64_t bitrate)
{
    wave_input(job)->audio->bit_rate = bitrate;
    return true;
}

bool ff_vive_wr_tag(uint64_t job, uint64_t tag)
{
    wave_input(job)->audio->codec_tag = tag;
    return true;
}

bool ff_vive_wr_codec(uint64_t job, uint64_t codec)
{
    wave_input(job)->audio->codec_id = codec;
    return true;
}

bool ff_vive_wr_mask(uint64_t job, uint64_t mask)
{
    av_channel_layout_from_mask(&wave_input(job)->audio->ch_layout, mask);
    return true;
}

bool ff_vive_wr_layout(uint64_t job, uint64_t channels)
{
    AVChannelLayout *layout = &wave_input(job)->audio->ch_layout;
    av_channel_layout_uninit(layout);
    layout->order = AV_CHANNEL_ORDER_UNSPEC;
    layout->nb_channels = channels;
    return true;
}

bool ff_vive_wr_guid(uint64_t job, uint64_t *base, uint64_t *high, uint64_t *low)
{
    WaveFormatInput *in = wave_input(job);
    ff_get_guid(in->pb, &in->subformat);
    *base = AV_RL32(in->subformat);
    *high = AV_RB64(in->subformat + 4);
    *low = AV_RB32(in->subformat + 12);
    return true;
}

bool ff_vive_wr_guid_codec(uint64_t job, uint64_t *codec)
{
    *codec = ff_codec_guid_get_id(ff_codec_wav_guids, wave_input(job)->subformat);
    return true;
}

bool ff_vive_wr_extra(uint64_t job, uint64_t bytes, uint64_t *status)
{
    WaveFormatInput *in = wave_input(job);
    *status = ff_get_extradata(in->format, in->audio, in->pb, bytes);
    return true;
}

bool ff_vive_wr_xma(uint64_t job, uint64_t *count, uint64_t *rate)
{
    const uint8_t *extra = wave_input(job)->audio->extradata;
    *count = AV_RL16(extra + 4);
    *rate = AV_RL32(extra + 12);
    return true;
}

bool ff_vive_wr_xma_channels(uint64_t job, uint64_t count, uint64_t *channels)
{
    AVCodecParameters *p = wave_input(job)->audio;
    return vive_waveformat_xma_channels(p->extradata, p->extradata_size, count, channels);
}

bool ff_vive_wr_fields(uint64_t job, uint64_t *rate, uint64_t *id, uint64_t *channels,
                       uint64_t *latm, uint64_t *g726)
{
    AVCodecParameters *p = wave_input(job)->audio;
    *rate = p->sample_rate;
    *id = p->codec_id;
    *channels = p->ch_layout.nb_channels;
    *latm = AV_CODEC_ID_AAC_LATM;
    *g726 = AV_CODEC_ID_ADPCM_G726;
    return true;
}

bool ff_vive_wr_lookup(uint64_t tag, uint64_t *codec, uint64_t *linear, uint64_t *floating,
                       uint64_t *ima, uint64_t *zork)
{
    *codec = ff_codec_get_id(ff_codec_wav_tags, tag);
    *linear = AV_CODEC_ID_PCM_S16LE;
    *floating = AV_CODEC_ID_PCM_F32LE;
    *ima = AV_CODEC_ID_ADPCM_IMA_WAV;
    *zork = AV_CODEC_ID_ADPCM_ZORK;
    return true;
}

bool ff_vive_wr_pcm(uint64_t bits, uint64_t floating, uint64_t signs, uint64_t *id)
{
    *id = ff_get_pcm_codec_id((int)bits, floating, 0, (int)signs);
    return true;
}

enum AVCodecID ff_wav_codec_get_id(unsigned int tag, int bits)
{
    uint64_t id;
    return vive_waveformat_codec_id(tag, (int64_t)bits, &id) ? (enum AVCodecID)id : AV_CODEC_ID_NONE;
}

int ff_get_wav_header(AVFormatContext *s, AVIOContext *pb, AVCodecParameters *p, int size, int big)
{
    WaveFormatInput job = { .format = s, .pb = pb, .audio = p };
    uint64_t status;
    return vive_waveformat_read((uintptr_t)&job, (int64_t)size, big, AVERROR_INVALIDDATA,
                                AVERROR_PATCHWELCOME, &status) ? (int)status : AVERROR_INVALIDDATA;
}
