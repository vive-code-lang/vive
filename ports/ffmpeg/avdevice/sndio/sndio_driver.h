/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sndio.h>

static SndioData *sio_state(uint64_t ptr) { return (void *)(uintptr_t)ptr; }
static struct sio_hdl *sio_handle(uint64_t ptr) { return (void *)(uintptr_t)ptr; }

static void movecb(void *opaque,int delta)
{
    SndioData *s=opaque;
    uint64_t next;
    if (vive_sndio_advance(s->hwpos,delta,s->channels,s->bps,&next)) s->hwpos=next;
}

bool ff_sio_open(uint64_t j,uint64_t name,uint64_t output,uint64_t *handle)
{
    *handle=(uintptr_t)sio_open((const char *)(uintptr_t)name,output ? SIO_PLAY : SIO_REC,0);
    return true;
}

bool ff_sio_params(uint64_t j,uint64_t handle,uint64_t output,uint64_t *ok,uint64_t *bits,uint64_t *sign,
                   uint64_t *channels,uint64_t *rate,uint64_t *requested,uint64_t *expected,
                   uint64_t *width,uint64_t *quantum,uint64_t *little)
{
    SndioData *s=sio_state(j);
    struct sio_par p;
    sio_initpar(&p);
    p.bits=16; p.sig=1; p.le=SIO_LE_NATIVE; p.rate=s->sample_rate;
    if (output) p.pchan=s->channels; else p.rchan=s->channels;
    *ok=sio_setpar(sio_handle(handle),&p) && sio_getpar(sio_handle(handle),&p);
    *bits=p.bits;*sign=p.sig;*rate=p.rate;*channels=output ? p.pchan : p.rchan;
    *requested=s->channels;*expected=s->sample_rate;*width=p.bps;*quantum=p.round;*little=p.le;
    return true;
}
bool ff_sio_buffer(uint64_t j,uint64_t bytes,uint64_t *ok)
{
    SndioData *s=sio_state(j);
    s->buffer=av_malloc(bytes);*ok=s->buffer!=NULL;
    return true;
}
bool ff_sio_configure(uint64_t j,uint64_t handle,uint64_t channels,uint64_t rate,uint64_t width,uint64_t size,uint64_t little)
{
    SndioData *s=sio_state(j);
    s->codec_id=little ? AV_CODEC_ID_PCM_S16LE : AV_CODEC_ID_PCM_S16BE;
    s->channels=channels;s->sample_rate=rate;s->bps=width;s->buffer_size=size;
    sio_onmove(sio_handle(handle),movecb,s);
    return true;
}
bool ff_sio_start(uint64_t h,uint64_t *ok) { *ok=sio_start(sio_handle(h));return true; }
bool ff_sio_release(uint64_t j) { av_freep(&sio_state(j)->buffer);return true; }
bool ff_sio_detach(uint64_t h) { sio_close(sio_handle(h));return true; }
bool ff_sio_commit(uint64_t j,uint64_t h) { sio_state(j)->hdl=sio_handle(h);return true; }

int ff_sndio_open(AVFormatContext *ctx,int output,const char *name)
{
    uint64_t code;
    return vive_sndio_open((uintptr_t)ctx->priv_data,(uintptr_t)name,output,AVERROR(EIO),&code)
        ? (int)code : AVERROR_BUG;
}
int ff_sndio_close(SndioData *s)
{
    uint64_t code;
    return vive_sndio_close((uintptr_t)s,(uintptr_t)s->hdl,&code) ? (int)code : AVERROR_BUG;
}
