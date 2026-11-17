/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tta_mux_exports.h"
#ifdef VIVE_TTA_MUX_TESTS
#include <stdlib.h>
#endif

typedef struct {
    AVFormatContext *format;
    AVPacket *packet;
    uint8_t prefix[14];
} TTAMuxJob;

static int tta_init(AVFormatContext *s)
{
    TTAMuxContext *tta=s->priv_data;
    AVCodecParameters *p=s->streams[0]->codecpar;
    uint64_t frame,rc,why;
    static const char *const errors[]={NULL,"Unsupported codec","Invalid TTA extradata","Sample rate too large"};
    if(!vive_tta_mux_init(p->codec_id==AV_CODEC_ID_TTA,!!p->extradata,p->extradata_size,p->sample_rate,
                          AVERROR_INVALIDDATA,AVERROR(EINVAL),&frame,&rc,&why))return AVERROR_EXTERNAL;
    if(why){
        av_log(s,AV_LOG_ERROR,"%s\n",errors[why]);return (int)(int64_t)rc;
    }
    tta->frame_size=frame;avpriv_set_pts_info(s->streams[0],64,1,p->sample_rate);return 0;
}

bool ff_vive_ttam_table_open(uint64_t raw,uint64_t *status)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;
    TTAMuxContext *tta=job->format->priv_data;
    *status=avio_open_dyn_buf(&tta->seek_table);return true;
}
bool ff_vive_ttam_table_drop(uint64_t raw)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;
    TTAMuxContext *tta=job->format->priv_data;
    ffio_free_dyn_buf(&tta->seek_table);return true;
}
bool ff_vive_ttam_begin_output(uint64_t raw)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;
    TTAMuxContext *tta=job->format->priv_data;
    ffio_init_checksum(job->format->pb,ff_crcEDB88320_update,UINT32_MAX);
    ffio_init_checksum(tta->seek_table,ff_crcEDB88320_update,UINT32_MAX);
    avio_write(job->format->pb,job->prefix,sizeof(job->prefix));return true;
}
static int tta_write_header(AVFormatContext *s)
{
    AVCodecParameters *p=s->streams[0]->codecpar;TTAMuxJob job={.format=s};
    uint64_t rc;
    size_t prefix_size=sizeof(job.prefix),extra_size=p->extradata?p->extradata_size:0;
#ifdef VIVE_TTA_MUX_TESTS
    if(getenv("VIVE_TTA_MUX_PREFIX_SHORT"))prefix_size--;
    if(getenv("VIVE_TTA_MUX_EXTRA_SHORT") && extra_size>=6)extra_size=5;
#endif
    if(!vive_tta_mux_header((uintptr_t)&job,p->extradata,extra_size,p->ch_layout.nb_channels,
                           p->bits_per_raw_sample,p->sample_rate,job.prefix,prefix_size,AVERROR_EXTERNAL,&rc))
        return AVERROR_EXTERNAL;
    return (int)(int64_t)rc;
}

bool ff_vive_ttam_queue_put(uint64_t raw,uint64_t packet,uint64_t *status,uint64_t *bytes,uint64_t *duration)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;TTAMuxContext *tta=job->format->priv_data;
    int rc=avpriv_packet_list_put(&tta->queue,(AVPacket *)(uintptr_t)packet,NULL,0);
    *status=rc;*bytes=0;*duration=0;
    if(rc>=0){
        *bytes=tta->queue.tail->pkt.size;
        *duration=(uint64_t)tta->queue.tail->pkt.duration;
    }
    return true;
}
bool ff_vive_ttam_table_word(uint64_t raw,uint64_t value)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;TTAMuxContext *tta=job->format->priv_data;
    avio_wl32(tta->seek_table,value);return true;
}
bool ff_vive_ttam_output_word(uint64_t raw,uint64_t value)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;avio_wl32(job->format->pb,value);return true;
}
static int tta_write_packet(AVFormatContext *s,AVPacket *pkt)
{
    TTAMuxJob job={.format=s};TTAMuxContext *tta=s->priv_data;
    uint64_t last,total,rc;
    if(!vive_tta_mux_packet((uintptr_t)&job,(uintptr_t)pkt,tta->frame_size,tta->last_frame,tta->nb_samples,
                            AVERROR_INVALIDDATA,AVERROR_EXTERNAL,&last,&total,&rc))return AVERROR_EXTERNAL;
    tta->last_frame=last;tta->nb_samples=total;
    if((int)(int64_t)rc==AVERROR_INVALIDDATA)av_log(s,AV_LOG_ERROR,"Invalid frame durations\n");
    return (int)(int64_t)rc;
}
bool ff_vive_ttam_output_crc(uint64_t raw,uint64_t *crc)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;*crc=(uint32_t)ffio_get_checksum(job->format->pb);return true;
}
bool ff_vive_ttam_table_crc(uint64_t raw,uint64_t *crc)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;TTAMuxContext *tta=job->format->priv_data;
    *crc=(uint32_t)ffio_get_checksum(tta->seek_table);return true;
}
bool ff_vive_ttam_flush_table(uint64_t raw)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;TTAMuxContext *tta=job->format->priv_data;
    uint8_t *p;int n=avio_get_dyn_buf(tta->seek_table,&p);
    avio_write(job->format->pb,p,n);return true;
}
bool ff_vive_ttam_take_packet(uint64_t raw,uint64_t *present)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;TTAMuxContext *tta=job->format->priv_data;
    *present=!!tta->queue.head;
    if(*present)avpriv_packet_list_get(&tta->queue,job->packet);
    return true;
}
bool ff_vive_ttam_emit_packet(uint64_t raw)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;
    avio_write(job->format->pb,job->packet->data,job->packet->size);return true;
}
bool ff_vive_ttam_unref_packet(uint64_t raw)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;av_packet_unref(job->packet);return true;
}
bool ff_vive_ttam_tags(uint64_t raw)
{
    TTAMuxJob *job=(void *)(uintptr_t)raw;ff_ape_write_tag(job->format);return true;
}
static int tta_write_trailer(AVFormatContext *s)
{
    TTAMuxJob job={.format=s,.packet=ffformatcontext(s)->pkt};TTAMuxContext *tta=s->priv_data;
    uint64_t rc;
    return vive_tta_mux_trailer((uintptr_t)&job,tta->nb_samples,&rc) ? (int)(int64_t)rc : AVERROR_EXTERNAL;
}
static void tta_deinit(AVFormatContext *s)
{
    AVPacket discard={0};TTAMuxJob job={.format=s,.packet=&discard};uint64_t rc;
    vive_tta_mux_close((uintptr_t)&job,&rc);
}
