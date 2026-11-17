/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tta_format_exports.h"

typedef struct {
    AVFormatContext *format;
    AVStream *stream;
    const uint8_t *header;
} TTAHeaderJob;

static int tta_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_tta_format_probe(p->buf,p->buf_size,&score) ? score : 0;
}

bool ff_vive_ttaf_new_stream(uint64_t raw,uint64_t hz,uint64_t ns,uint64_t frame,uint64_t tail,
                             uint64_t total,uint64_t *handle,uint64_t *status)
{
    TTAHeaderJob *job=(void *)(uintptr_t)raw;
    TTAContext *c=job->format->priv_data;
    c->frame_size=frame;c->last_frame_size=tail;c->totalframes=total;c->currentframe=0;
    job->stream=avformat_new_stream(job->format,NULL);
    *handle=raw;
    *status=job->stream ? 0 : AVERROR(ENOMEM);
    if(job->stream) {
        avpriv_set_pts_info(job->stream,64,1,hz);
        job->stream->start_time=0;
        job->stream->duration=ns;
    }
    return true;
}

bool ff_vive_ttaf_extradata(uint64_t raw,uint64_t *pos,uint64_t *status)
{
    TTAHeaderJob *job=(void *)(uintptr_t)raw;
    int rc=ff_alloc_extradata(job->stream->codecpar,22);
    *pos=0;*status=rc;
    if(rc<0) return true;
    memcpy(job->stream->codecpar->extradata,job->header,22);
    int64_t p=avio_tell(job->format->pb);
    if(p<0)*status=p;
    else *pos=p;
    return true;
}

bool ff_vive_ttaf_begin_table(uint64_t raw)
{
    TTAHeaderJob *job=(void *)(uintptr_t)raw;
    ffio_init_checksum(job->format->pb,ff_crcEDB88320_update,UINT32_MAX);
    return true;
}

bool ff_vive_ttaf_size(uint64_t raw,uint64_t *size,uint64_t *eof)
{
    TTAHeaderJob *job=(void *)(uintptr_t)raw;
    *size=avio_rl32(job->format->pb);
    *eof=!!avio_feof(job->format->pb);
    return true;
}

bool ff_vive_ttaf_add(uint64_t raw,uint64_t pos,uint64_t stamp,uint64_t size,uint64_t *status)
{
    TTAHeaderJob *job=(void *)(uintptr_t)raw;
    *status=av_add_index_entry(job->stream,(int64_t)pos,(int64_t)stamp,(int)size,0,AVINDEX_KEYFRAME);
    return true;
}

bool ff_vive_ttaf_end_table(uint64_t raw,uint64_t *crc,uint64_t *stored)
{
    TTAHeaderJob *job=(void *)(uintptr_t)raw;
    *crc=(uint32_t)ffio_get_checksum(job->format->pb)^UINT32_MAX;
    *stored=avio_rl32(job->format->pb);
    return true;
}

bool ff_vive_ttaf_publish_stream(uint64_t raw,uint64_t ch,uint64_t bits,uint64_t rate)
{
    TTAHeaderJob *job=(void *)(uintptr_t)raw;
    AVCodecParameters *par=job->stream->codecpar;
    par->codec_type=AVMEDIA_TYPE_AUDIO;par->codec_id=AV_CODEC_ID_TTA;
    par->ch_layout.nb_channels=ch;par->sample_rate=rate;par->bits_per_coded_sample=bits;
    return true;
}

bool ff_vive_ttaf_tags(uint64_t raw)
{
    TTAHeaderJob *job=(void *)(uintptr_t)raw;
    int64_t pos=avio_tell(job->format->pb);
    ff_ape_parse_tag(job->format);
    avio_seek(job->format->pb,pos,SEEK_SET);
    return true;
}

static int tta_read_header(AVFormatContext *s)
{
    static const char *const errors[]={NULL,NULL,"nonsense samplerate","invalid number of samples",
                                      "Header CRC error",NULL,"Seek table CRC error"};
    uint8_t header[22];
    uint64_t rc,why,total;
    TTAHeaderJob job={s,NULL,header};
    ff_id3v1_read(s);
    int ret=ffio_read_size(s->pb,header,sizeof(header));
    if(ret<0)return ret;
    if(!vive_tta_read_stream((uintptr_t)&job,header,sizeof(header),!!(s->error_recognition&AV_EF_CRCCHECK),
                             !!(s->pb->seekable&AVIO_SEEKABLE_NORMAL),AVERROR_INVALIDDATA,AVERROR_EXTERNAL,
                             &rc,&why,&total))return AVERROR_EXTERNAL;
    if(why==5)av_log(s,AV_LOG_ERROR,"totalframes %d invalid\n",(int)total);
    else if(why<FF_ARRAY_ELEMS(errors)&&errors[why])av_log(s,AV_LOG_ERROR,"%s\n",errors[why]);
    return (int)(int64_t)rc;
}

bool ff_vive_ttaf_entry(uint64_t raw,uint64_t index,uint64_t *size,uint64_t *stamp)
{
    AVFormatContext *s=(void *)(uintptr_t)raw;
    const AVIndexEntry *e=&ffstream(s->streams[0])->index_entries[index];
    *size=e->size;*stamp=e->timestamp;return true;
}

bool ff_vive_ttaf_packet_time(uint64_t raw,uint64_t stamp,uint64_t duration)
{
    AVPacket *p=(void *)(uintptr_t)raw;
    p->dts=(int64_t)stamp;p->duration=duration;return true;
}

static int tta_read_packet(AVFormatContext *s,AVPacket *p)
{
    TTAContext *c=s->priv_data;
    uint64_t rc,next,reason;
    if(!vive_tta_read_packet((uintptr_t)s,(uintptr_t)s->pb,(uintptr_t)p,c->currentframe,c->totalframes,
                             ffstream(s->streams[0])->nb_index_entries,c->frame_size,c->last_frame_size,
                             AVERROR_EOF,AVERROR_INVALIDDATA,&rc,&next,&reason))return AVERROR_EXTERNAL;
    c->currentframe=next;
    if(reason)av_log(s,AV_LOG_ERROR,"Index entry disappeared\n");
    return (int)(int64_t)rc;
}

bool ff_vive_ttaf_find(uint64_t raw,uint64_t stream,uint64_t timestamp,uint64_t flags,uint64_t *index,uint64_t *pos)
{
    AVFormatContext *s=(void *)(uintptr_t)raw;AVStream *st=s->streams[stream];
    int i=av_index_search_timestamp(st,(int64_t)timestamp,(int)flags);
    *index=i;*pos=i<0 ? 0 : ffstream(st)->index_entries[i].pos;return true;
}

bool ff_vive_ttaf_seek_pos(uint64_t raw,uint64_t pos,uint64_t *rc)
{
    AVFormatContext *s=(void *)(uintptr_t)raw;
    *rc=avio_seek(s->pb,(int64_t)pos,SEEK_SET);return true;
}

static int tta_read_seek(AVFormatContext *s,int stream_index,int64_t timestamp,int flags)
{
    TTAContext *c=s->priv_data;uint64_t rc,next;
    if(!vive_tta_read_seek((uintptr_t)s,stream_index,timestamp,flags,c->currentframe,&rc,&next))
        return AVERROR_EXTERNAL;
    c->currentframe=next;return (int)(int64_t)rc;
}
