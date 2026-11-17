/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg DSD decoder, copyright 2014 Peter Ross. */
#include "dsd_checked.h"
#include <stddef.h>

typedef struct DSDJob { AVCodecContext *av; AVFrame *frame; const AVPacket *packet; } DSDJob;

static int dsd_is_lsb(enum AVCodecID id)
{
    return id == AV_CODEC_ID_DSD_LSBF || id == AV_CODEC_ID_DSD_LSBF_PLANAR;
}
bool ff_vive_dsd_tables(uint64_t h)
{
    ff_init_dsd_data();
    return true;
}
bool ff_vive_dsd_contexts(uint64_t h, uint64_t channels, uint64_t *ok)
{
    AVCodecContext *av = (void *)(uintptr_t)h;
    av->priv_data = av_malloc_array(channels,sizeof(DSDContext));
    *ok = !!av->priv_data;
    return true;
}
bool ff_vive_dsd_initialize(uint64_t h, uint64_t channels, uint64_t lsbf)
{
    AVCodecContext *av = (void *)(uintptr_t)h;
    av->sample_fmt = AV_SAMPLE_FMT_FLTP;
    return vive_dsd_initialize(av->priv_data,channels*sizeof(DSDContext),sizeof(DSDContext),
                               offsetof(DSDContext,pos),channels,lsbf,HAVE_BIGENDIAN);
}
static int decode_init(AVCodecContext *av)
{
    uint64_t code;
    return vive_dsd_open((uintptr_t)av,av->ch_layout.nb_channels,dsd_is_lsb(av->codec_id),
                         (int64_t)AVERROR_INVALIDDATA,(int64_t)AVERROR(ENOMEM),&code) ? (int)code : AVERROR_INVALIDDATA;
}
static int dsd_channel(AVCodecContext *av, void *data, int channel, int thread)
{
    DSDJob *j = data;
    DSDContext *s = av->priv_data;
    uint64_t offset, stride;
    int planar = av->codec_id == AV_CODEC_ID_DSD_LSBF_PLANAR || av->codec_id == AV_CODEC_ID_DSD_MSBF_PLANAR;
    if (!vive_dsd_channel_layout(planar,j->frame->nb_samples,av->ch_layout.nb_channels,channel,&offset,&stride))
        return AVERROR_INVALIDDATA;
    ff_dsd2pcm_translate(&s[channel],j->frame->nb_samples,dsd_is_lsb(av->codec_id),j->packet->data+offset,
                         stride,(float *)j->frame->extended_data[channel],1);
    return 0;
}
bool ff_vive_dsd_buffer(uint64_t h, uint64_t count, uint64_t *code)
{
    DSDJob *j = (void *)(uintptr_t)h;
    j->frame->nb_samples = count;
    *code = (int64_t)ff_get_buffer(j->av,j->frame,0);
    return true;
}
bool ff_vive_dsd_execute(uint64_t h, uint64_t channels)
{
    DSDJob *j = (void *)(uintptr_t)h;
    j->av->execute2(j->av,dsd_channel,j,NULL,channels);
    return true;
}
static int decode_frame(AVCodecContext *av, AVFrame *frame, int *got, AVPacket *pkt)
{
    uint64_t code, emitted;
    DSDJob j = { av,frame,pkt };
    if (!vive_dsd_frame((uintptr_t)&j,pkt->size,av->ch_layout.nb_channels,&code,&emitted))
        return AVERROR_INVALIDDATA;
    if (emitted) *got = 1;
    return (int)code;
}
