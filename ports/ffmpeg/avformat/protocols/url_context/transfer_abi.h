/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveURLTransfer {
    URLContext *h;
    uint8_t *dst;
    const uint8_t *src;
} ViveURLTransfer;

bool ff_vive_ctx_interrupted(uint64_t arg,uint64_t *interrupted)
{
    URLContext *h=((ViveURLTransfer *)(uintptr_t)arg)->h;
    *interrupted=ff_check_interrupt(&h->interrupt_callback);return true;
}
bool ff_vive_ctx_transfer(uint64_t arg,uint64_t writing,uint64_t at,uint64_t size,uint64_t *result,
                          uint64_t *flags,uint64_t *timeout)
{
    ViveURLTransfer *io=(ViveURLTransfer *)(uintptr_t)arg;
    *result=writing?io->h->prot->url_write(io->h,at?io->src+at:io->src,(int)size):
                    io->h->prot->url_read(io->h,at?io->dst+at:io->dst,(int)size);
    *flags=io->h->flags;*timeout=io->h->rw_timeout;return true;
}
bool ff_vive_ctx_clock(uint64_t *now) { *now=av_gettime_relative();return true; }
bool ff_vive_ctx_pause(uint64_t job) { av_usleep(1000);return true; }
bool ff_vive_ctx_errors(uint64_t *intr,uint64_t *again,uint64_t *eof,uint64_t *canceled,uint64_t *io,uint64_t *unsupported)
{
    *intr=AVERROR(EINTR);*again=AVERROR(EAGAIN);*eof=AVERROR_EOF;*canceled=AVERROR_EXIT;
    *io=AVERROR(EIO);*unsupported=AVERROR(ENOSYS);return true;
}
static av_always_inline int vive_url_transfer(URLContext *h,uint8_t *dst,const uint8_t *src,int size,int min,int write)
{
    ViveURLTransfer job={h,dst,src};uint64_t result;
    return vive_url_context_transfer((uintptr_t)&job,write,size,min,h->flags,h->max_packet_size,&result)
           ?(int)result:AVERROR_BUG;
}
int ffurl_read2(void *h,uint8_t *buf,int size) { return vive_url_transfer(h,buf,NULL,size,1,0); }
int ffurl_read_complete(URLContext *h,unsigned char *buf,int size)
{
    return vive_url_transfer(h,buf,NULL,size,size,0);
}
int ffurl_write2(void *h,const uint8_t *buf,int size) { return vive_url_transfer(h,NULL,buf,size,size,1); }
bool ff_vive_ctx_seek(uint64_t arg,uint64_t pos,uint64_t origin,uint64_t *result)
{
    URLContext *h=(URLContext *)(uintptr_t)arg;
    *result=h->prot->url_seek?h->prot->url_seek(h,(int64_t)pos,(int)origin):AVERROR(ENOSYS);return true;
}
int64_t ffurl_seek2(void *opaque,int64_t pos,int whence)
{
    URLContext *h=opaque;uint64_t r;
    return vive_url_context_seek((uintptr_t)h,pos,whence,AVSEEK_FORCE,!!h->prot->url_seek,AVERROR(ENOSYS),&r)
           ?(int64_t)r:AVERROR_BUG;
}
int64_t ffurl_size(URLContext *h)
{
    uint64_t r;
    return vive_url_context_size((uintptr_t)h,AVSEEK_SIZE,SEEK_CUR,SEEK_END,SEEK_SET,&r)?(int64_t)r:AVERROR_BUG;
}
