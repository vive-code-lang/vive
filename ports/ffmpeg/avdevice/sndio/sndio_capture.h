/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sndio.h>
static AVFormatContext *sio_input(uint64_t h) { return (void *)(uintptr_t)h; }
static SndioData *sio_record(uint64_t h) { return sio_input(h)->priv_data; }
bool ff_sio_stream(uint64_t h,uint64_t *st) { *st=(uintptr_t)avformat_new_stream(sio_input(h),NULL);return true; }
bool ff_sio_record_connect(uint64_t h,uint64_t *code)
{
    AVFormatContext *s=sio_input(h);*code=ff_sndio_open(s,0,s->url);return true;
}
bool ff_sio_describe(uint64_t job,uint64_t handle)
{
    SndioData *s=sio_record(job);AVStream *st=(void *)(uintptr_t)handle;
    st->codecpar->codec_type=AVMEDIA_TYPE_AUDIO;st->codecpar->codec_id=s->codec_id;
    st->codecpar->sample_rate=s->sample_rate;st->codecpar->ch_layout.nb_channels=s->channels;
    avpriv_set_pts_info(st,64,1,1000000);return true;
}
bool ff_sio_allocate(uint64_t h,uint64_t p,uint64_t *code)
{
    *code=av_new_packet((void *)(uintptr_t)p,sio_record(h)->buffer_size);return true;
}
bool ff_sio_read(uint64_t h,uint64_t ptr,uint64_t *n,uint64_t *eof)
{
    SndioData *s=sio_record(h);AVPacket *p=(void *)(uintptr_t)ptr;
    *n=sio_read(s->hdl,p->data,p->size);*eof=sio_eof(s->hdl);
    return true;
}
bool ff_sio_drop(uint64_t p) { av_packet_unref((void *)(uintptr_t)p);return true; }
bool ff_sio_positions(uint64_t h,uint64_t *hw,uint64_t *sw,uint64_t *width,uint64_t *channels,uint64_t *rate,uint64_t *now)
{
    SndioData *s=sio_record(h);
    *hw=s->hwpos;*sw=s->softpos;*width=s->bps;*channels=s->channels;*rate=s->sample_rate;*now=av_gettime();
    return true;
}
bool ff_sio_publish(uint64_t h,uint64_t ptr,uint64_t n,uint64_t soft,uint64_t pts)
{
    AVPacket *p=(void *)(uintptr_t)ptr;p->size=n;p->pts=pts;sio_record(h)->softpos=soft;
    return true;
}
bool ff_sio_record_close(uint64_t h) { ff_sndio_close(sio_record(h));return true; }
static av_cold int audio_read_header(AVFormatContext *s)
{
    uint64_t code;return vive_sndio_input_open((uintptr_t)s,AVERROR(ENOMEM),&code) ? (int)code : AVERROR_BUG;
}
static int audio_read_packet(AVFormatContext *s,AVPacket *p)
{
    uint64_t code;return vive_sndio_input_packet((uintptr_t)s,(uintptr_t)p,AVERROR_EOF,&code) ? (int)code : AVERROR_BUG;
}
static av_cold int audio_read_close(AVFormatContext *s)
{
    uint64_t code;return vive_sndio_input_close((uintptr_t)s,&code) ? (int)code : AVERROR_BUG;
}
