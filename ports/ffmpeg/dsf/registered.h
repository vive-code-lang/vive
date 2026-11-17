/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "dsf_exports.h"

typedef struct DSFJob {
    AVFormatContext *format;
    AVIOContext *io;
    DSFContext *state;
    AVStream *stream;
    AVPacket *packet;
    ID3v2ExtraMeta *tags;
} DSFJob;
static DSFJob *dsf_job(uint64_t h) { return (void *)(uintptr_t)h; }
static DSFContext *dsf_state(uint64_t h) { return dsf_job(h)->state; }
static AVCodecParameters *dsf_params(uint64_t h) { return dsf_job(h)->stream->codecpar; }
static AVIOContext *dsf_io(uint64_t h) { return dsf_job(h)->io; }

bool ff_vive_dsf_scalar(uint64_t h, uint64_t width, uint64_t *value)
{
    *value = width == 4 ? avio_rl32(dsf_io(h)) : avio_rl64(dsf_io(h));
    return true;
}
bool ff_vive_dsf_skip(uint64_t h, uint64_t bytes) { avio_skip(dsf_io(h), bytes); return true; }
bool ff_vive_dsf_seek(uint64_t h, uint64_t pos, uint64_t *result) { *result=avio_seek(dsf_io(h),pos,SEEK_SET); return true; }
bool ff_vive_dsf_seek_metadata(uint64_t h, uint64_t pos, uint64_t *result)
{
    *result = avio_seek(dsf_job(h)->format->pb, pos, SEEK_SET);
    return true;
}
bool ff_vive_dsf_can_seek(uint64_t h, uint64_t *result)
{
    *result = dsf_io(h)->seekable & AVIO_SEEKABLE_NORMAL;
    return true;
}
bool ff_vive_dsf_channel_count(uint64_t h, uint64_t *result)
{
    *result = dsf_params(h)->ch_layout.nb_channels;
    return true;
}
bool ff_vive_dsf_sample_rate(uint64_t h, uint64_t *result)
{
    *result = dsf_params(h)->sample_rate;
    return true;
}
bool ff_vive_dsf_block_align(uint64_t h, uint64_t *result)
{
    *result = dsf_params(h)->block_align;
    return true;
}
bool ff_vive_dsf_data_offset(uint64_t h, uint64_t *result)
{
    *result = ffformatcontext(dsf_job(h)->format)->data_offset;
    return true;
}
bool ff_vive_dsf_data_end(uint64_t h, uint64_t *result)
{
    *result = dsf_state(h)->data_end;
    return true;
}
bool ff_vive_dsf_tell(uint64_t h, uint64_t *pos) { *pos=avio_tell(dsf_io(h)); return true; }
bool ff_vive_dsf_new_stream(uint64_t h,uint64_t *status)
{
    DSFJob *j=dsf_job(h);
    j->stream=avformat_new_stream(j->format,NULL);
    *status=j->stream ? 0 : AVERROR(ENOMEM);
    return true;
}
bool ff_vive_dsf_tags(uint64_t h, uint64_t *present)
{
    DSFJob *j=dsf_job(h);
    ff_id3v2_read(j->format, ID3v2_DEFAULT_MAGIC, &j->tags,0);
    *present=j->tags!=NULL;
    return true;
}
bool ff_vive_dsf_pictures(uint64_t h) { DSFJob *j=dsf_job(h);ff_id3v2_parse_apic(j->format,j->tags);return true; }
bool ff_vive_dsf_chapters(uint64_t h) { DSFJob *j=dsf_job(h);ff_id3v2_parse_chapters(j->format,j->tags);return true; }
bool ff_vive_dsf_release_tags(uint64_t h) { ff_id3v2_free_extra_meta(&dsf_job(h)->tags);return true; }
bool ff_vive_dsf_layout(uint64_t h,uint64_t type,uint64_t *count)
{
    static const AVChannelLayout layouts[] = {
        {.order=AV_CHANNEL_ORDER_UNSPEC}, AV_CHANNEL_LAYOUT_MONO, AV_CHANNEL_LAYOUT_STEREO,
        AV_CHANNEL_LAYOUT_SURROUND, AV_CHANNEL_LAYOUT_QUAD, AV_CHANNEL_LAYOUT_4POINT0,
        AV_CHANNEL_LAYOUT_5POINT0_BACK, AV_CHANNEL_LAYOUT_5POINT1_BACK,
    };
    dsf_params(h)->ch_layout=layouts[type];
    *count=dsf_params(h)->ch_layout.nb_channels;
    return true;
}
bool ff_vive_dsf_audio(uint64_t h) { dsf_params(h)->codec_type=AVMEDIA_TYPE_AUDIO;return true; }
bool ff_vive_dsf_channels(uint64_t h,uint64_t count) { dsf_params(h)->ch_layout.nb_channels=count;return true; }
bool ff_vive_dsf_rate(uint64_t h,uint64_t rate) { dsf_params(h)->sample_rate=rate;return true; }
bool ff_vive_dsf_codec(uint64_t h,uint64_t high)
{
    dsf_params(h)->codec_id=high ? AV_CODEC_ID_DSD_MSBF_PLANAR : AV_CODEC_ID_DSD_LSBF_PLANAR;
    return true;
}
bool ff_vive_dsf_audio_bytes(uint64_t h,uint64_t size) { dsf_state(h)->audio_size=size;return true; }
bool ff_vive_dsf_align(uint64_t h,uint64_t size) { dsf_params(h)->block_align=size;return true; }
bool ff_vive_dsf_bitrate(uint64_t h,uint64_t rate) { dsf_params(h)->bit_rate=rate;return true; }
bool ff_vive_dsf_clock(uint64_t h,uint64_t rate) { avpriv_set_pts_info(dsf_job(h)->stream,64,1,rate);return true; }
bool ff_vive_dsf_end(uint64_t h,uint64_t pos) { dsf_state(h)->data_end=pos;return true; }
bool ff_vive_dsf_data(uint64_t h,uint64_t bytes,uint64_t end)
{
    dsf_state(h)->data_size=bytes;dsf_state(h)->data_end=end;return true;
}
bool ff_vive_dsf_message(uint64_t h,uint64_t event,uint64_t arg)
{
    AVFormatContext *s=dsf_job(h)->format;
    switch(event) {
    case 0: avpriv_request_sample(s,"unknown format version");break;
    case 1: avpriv_request_sample(s,"unknown format id");break;
    case 2: avpriv_request_sample(s,"channel type %i",(int)arg);break;
    case 3: av_log(s,AV_LOG_ERROR,"Channel count mismatch\n");break;
    case 4: avpriv_request_sample(s,"unknown most significant bit");break;
    case 5: avpriv_request_sample(s,"block_align invalid");break;
    }
    return true;
}
bool ff_vive_dsf_allocate(uint64_t h,uint64_t bytes,uint64_t *status)
{
    *status=av_new_packet(dsf_job(h)->packet,bytes);
    return true;
}
bool ff_vive_dsf_read_channel(uint64_t h,uint64_t offset,uint64_t bytes,uint64_t *actual)
{
    AVPacket *pkt=dsf_job(h)->packet;
    if (offset>(size_t)pkt->size || bytes>(size_t)pkt->size-offset) return false;
    *actual=avio_read(dsf_io(h),pkt->data+offset,bytes);
    return true;
}
bool ff_vive_dsf_packet(uint64_t h,uint64_t bytes,uint64_t *status)
{
    *status=av_get_packet(dsf_io(h),dsf_job(h)->packet,bytes);
    return true;
}
bool ff_vive_dsf_stamp(uint64_t h,uint64_t pts,uint64_t duration,uint64_t explicit_pos,uint64_t pos)
{
    AVPacket *p=dsf_job(h)->packet;
    if(explicit_pos)p->pos=pos;
    p->stream_index=0;p->pts=pts;p->duration=duration;
    return true;
}
static int dsf_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_dsf_probe(p->buf,p->buf_size,AVPROBE_SCORE_MAX,&score) ? score : 0;
}
static int dsf_read_header(AVFormatContext *s)
{
    DSFJob job={.format=s,.io=s->pb,.state=s->priv_data};
    uint64_t rc;
    return vive_dsf_header((uintptr_t)&job,AVERROR_INVALIDDATA,AVERROR(EINVAL),&rc)
        ? (int)rc : AVERROR_INVALIDDATA;
}
static int dsf_read_packet(AVFormatContext *s,AVPacket *p)
{
    DSFJob job={.format=s,.io=s->pb,.state=s->priv_data,.stream=s->streams[0],.packet=p};
    DSFContext *d=s->priv_data;
    AVCodecParameters *par=job.stream->codecpar;
    uint64_t rc;
    return vive_dsf_packet((uintptr_t)&job,avio_tell(s->pb),d->data_end,d->data_size,d->audio_size,
                          par->ch_layout.nb_channels,par->block_align,
                          AVERROR_EOF,AVERROR_INVALIDDATA,&rc) ? (int)rc : AVERROR_INVALIDDATA;
}
