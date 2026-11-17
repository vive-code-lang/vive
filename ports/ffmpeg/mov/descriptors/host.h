/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "context.h"
static Mp4DescriptorIO *mp4_descriptor(uint64_t token) { return (Mp4DescriptorIO *)(uintptr_t)token; }

bool ff_vive_md_uint(uint64_t job, uint64_t width, uint64_t *value)
{
    AVIOContext *pb = mp4_descriptor(job)->pb;
    switch (width) {
    case 1: *value = avio_r8(pb); break;
    case 2: *value = avio_rb16(pb); break;
    case 3: *value = avio_rb24(pb); break;
    default: *value = avio_rb32(pb);
    }
    return true;
}

bool ff_vive_md_skip(uint64_t job, uint64_t bytes)
{
    avio_skip(mp4_descriptor(job)->pb, bytes);
    return true;
}

bool ff_vive_md_store(uint64_t target, uint64_t value)
{
    *(int *)(uintptr_t)target = value;
    return true;
}

bool ff_vive_md_trace(uint64_t job, uint64_t type, uint64_t first, uint64_t second)
{
    void *log = mp4_descriptor(job)->log;
    switch (type) {
    case 0: av_log(log, AV_LOG_TRACE, "MPEG-4 description: tag=0x%02x len=%d\n", (int)first, (int)second); break;
    case 1: av_log(log, AV_LOG_TRACE, "esds object type id 0x%02x\n", (int)first); break;
    case 2: av_log(log, AV_LOG_TRACE, "Specific MPEG-4 header len=%d\n", (int)first); break;
    }
    return true;
}

bool ff_vive_md_count(uint64_t job, uint64_t *count)
{
    AVFormatContext *s = mp4_descriptor(job)->log;
    *count = s->nb_streams;
    return true;
}

bool ff_vive_md_select(uint64_t job, uint64_t index)
{
    Mp4DescriptorIO *io = mp4_descriptor(job);
    AVFormatContext *s = io->log;
    io->stream = s->streams[index];
    return true;
}

bool ff_vive_md_bitrate(uint64_t job, uint64_t bitrate)
{
    mp4_descriptor(job)->stream->codecpar->bit_rate = bitrate;
    return true;
}

bool ff_vive_md_lookup(uint64_t object, uint64_t *codec)
{
    *codec = ff_codec_get_id(ff_mp4_obj_type, object);
    return true;
}

bool ff_vive_md_set_codec(uint64_t job, uint64_t codec)
{
    mp4_descriptor(job)->stream->codecpar->codec_id = codec;
    return true;
}

bool ff_vive_md_extra(uint64_t job, uint64_t size, uint64_t *status)
{
    Mp4DescriptorIO *io = mp4_descriptor(job);
    *status = ff_get_extradata(io->log, io->stream->codecpar, io->pb, size);
    return true;
}

bool ff_vive_md_fields(uint64_t job, uint64_t *codec, uint64_t *channels, uint64_t *aac)
{
    AVCodecParameters *p = mp4_descriptor(job)->stream->codecpar;
    *codec = p->codec_id;
    *channels = p->ch_layout.nb_channels;
    *aac = AV_CODEC_ID_AAC;
    return true;
}

bool ff_vive_md_audio(uint64_t job, uint64_t *status, uint64_t *channels, uint64_t *object,
                      uint64_t *ext, uint64_t *rate, uint64_t *extended, uint64_t *index)
{
    Mp4DescriptorIO *io = mp4_descriptor(job);
    AVCodecParameters *p = io->stream->codecpar;
    MPEG4AudioConfig cfg = {0};
    *status = avpriv_mpeg4audio_get_config2(&cfg, p->extradata, p->extradata_size, 1, io->log);
    *channels = cfg.channels;
    *object = cfg.object_type;
    *ext = cfg.ext_object_type;
    *rate = cfg.sample_rate;
    *extended = cfg.ext_sample_rate;
    *index = cfg.sampling_index;
    return true;
}

bool ff_vive_md_layout(uint64_t job, uint64_t channels)
{
    AVChannelLayout *layout = &mp4_descriptor(job)->stream->codecpar->ch_layout;
    av_channel_layout_uninit(layout);
    layout->order = AV_CHANNEL_ORDER_UNSPEC;
    layout->nb_channels = channels;
    return true;
}

bool ff_vive_md_mp3_rate(uint64_t index, uint64_t *rate)
{
    *rate = ff_mpa_freq_tab[index];
    return true;
}

bool ff_vive_md_hz(uint64_t job, uint64_t rate)
{
    mp4_descriptor(job)->stream->codecpar->sample_rate = rate;
    return true;
}

bool ff_vive_md_trace_audio(uint64_t job, uint64_t channels, uint64_t object, uint64_t ext,
                            uint64_t rate, uint64_t extended)
{
    av_log(mp4_descriptor(job)->log, AV_LOG_TRACE, "mp4a config channels %d obj %d ext obj %d "
           "sample rate %d ext sample rate %d\n", (int)channels, (int)object, (int)ext, (int)rate, (int)extended);
    return true;
}

bool ff_vive_md_audio_codec(uint64_t job, uint64_t role)
{
    static const enum AVCodecID audio[] = { AV_CODEC_ID_AAC, AV_CODEC_ID_MP3ON4, AV_CODEC_ID_MP4ALS };
    mp4_descriptor(job)->stream->codecpar->codec_id = audio[role];
    return true;
}

int ff_mp4_read_descr_len(AVIOContext *pb)
{
    Mp4DescriptorIO io = { NULL, pb, NULL };
    uint64_t size;
    return vive_mp4_desc_length((uintptr_t)&io, &size) ? (int)size : 0;
}

int ff_mp4_read_descr(void *log, AVIOContext *pb, int *tag)
{
    Mp4DescriptorIO io = { log, pb, NULL };
    uint64_t size;
    return vive_mp4_desc_descriptor((uintptr_t)&io, (uintptr_t)tag, &size) ? (int)size : 0;
}

void ff_mp4_parse_es_descr(AVIOContext *pb, int *es_id)
{
    Mp4DescriptorIO io = { NULL, pb, NULL };
    vive_mp4_desc_elementary((uintptr_t)&io, (uintptr_t)es_id);
}

int ff_mp4_read_dec_config_descr(void *log, AVStream *stream, AVIOContext *pb)
{
    Mp4DescriptorIO io = { log, pb, stream };
    uint64_t status;
    return vive_mp4_desc_decoder((uintptr_t)&io, AVERROR_INVALIDDATA, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}
