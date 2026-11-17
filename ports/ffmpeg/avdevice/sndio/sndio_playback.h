/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sndio.h>
static AVFormatContext *sio_output(uint64_t h) { return (void *)(uintptr_t)h; }
static SndioData *sio_play(uint64_t h) { return sio_output(h)->priv_data; }
bool ff_sio_play_connect(uint64_t h,uint64_t *code)
{
    AVFormatContext *ctx=sio_output(h);SndioData *s=ctx->priv_data;
    s->sample_rate=ctx->streams[0]->codecpar->sample_rate;s->channels=ctx->streams[0]->codecpar->ch_layout.nb_channels;
    *code=ff_sndio_open(ctx,1,ctx->url);
    return true;
}
bool ff_sio_capacity(uint64_t h,uint64_t *used,uint64_t *size)
{
    SndioData *s=sio_play(h);*used=s->buffer_offset;*size=s->buffer_size;return true;
}
bool ff_sio_consumed(uint64_t h,uint64_t used,uint64_t added)
{
    SndioData *s=sio_play(h);
    if (used && added) {
        memmove(s->buffer,s->buffer+added,used-added);
        used-=added;
    }
    s->softpos+=added;s->buffer_offset=used;return true;
}
bool ff_sio_store(uint64_t h,uint64_t at,const uint8_t *input,size_t n)
{
    memcpy(sio_play(h)->buffer+at,input,n);return true;
}
bool ff_sio_write(uint64_t h,uint64_t at,uint64_t count,uint64_t *n,uint64_t *eof)
{
    SndioData *s=sio_play(h);*n=sio_write(s->hdl,s->buffer+at,count);*eof=sio_eof(s->hdl);return true;
}
bool ff_sio_play_close(uint64_t h) { ff_sndio_close(sio_play(h));return true; }
static av_cold int audio_write_header(AVFormatContext *s)
{
    uint64_t code;return vive_sndio_output_open((uintptr_t)s,&code) ? (int)code : AVERROR_BUG;
}
static int audio_write_packet(AVFormatContext *s,AVPacket *p)
{
    uint64_t code;return vive_sndio_output_packet((uintptr_t)s,p->data,p->size,AVERROR(EIO),&code) ? (int)code : AVERROR_BUG;
}
static int audio_write_trailer(AVFormatContext *s)
{
    uint64_t code;return vive_sndio_output_close((uintptr_t)s,AVERROR(EIO),&code) ? (int)code : AVERROR_BUG;
}
