/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_buf_alloc(uint64_t ref,uint64_t n)
{
    BufferIO *op=buf_job(ref);op->allocated=av_malloc(n);return op->allocated!=NULL;
}
bool ff_vive_buf_install(uint64_t ref,uint64_t cap,uint64_t original,uint64_t at,uint64_t end,uint64_t high)
{
    BufferIO *op=buf_job(ref);AVIOContext *s=op->s;
    if(op->allocated){av_free(s->buffer);s->buffer=op->allocated;op->allocated=NULL;}
    s->buffer_size=cap;if(original)ffiocontext(s)->orig_buffer_size=cap;
    s->buf_ptr=s->buffer+at;s->buf_end=s->buffer+end;
    if(high!=UINT64_MAX)s->buf_ptr_max=s->buffer+high;
    if(!original)s->checksum_ptr=s->buffer;
    return true;
}
bool ff_vive_buf_retain(uint64_t ref,uint64_t fresh,uint64_t offset,uint64_t n)
{
    BufferIO *op=buf_job(ref);uint8_t *src=op->s->buffer+offset;
    if(fresh)memcpy(op->allocated,src,n);else memmove(op->s->buffer,src,n);return true;
}
bool ff_vive_buf_accumulate(uint64_t ref)
{
    AVIOContext *s=buf_context(ref);
    if(s->update_checksum && s->buf_ptr>s->checksum_ptr)
        s->checksum=s->update_checksum(s->checksum,s->checksum_ptr,s->buf_ptr-s->checksum_ptr);
    return true;
}
bool ff_vive_buf_limit(uint64_t ref,uint64_t *maxsize){*maxsize=ffiocontext(buf_context(ref))->maxsize;return true;}
bool ff_vive_buf_set_limit(uint64_t ref,uint64_t size){ffiocontext(buf_context(ref))->maxsize=(int64_t)size;return true;}
bool ff_vive_buf_truncate(uint64_t ref,uint64_t old,uint64_t n,uint64_t remaining)
{
    av_log(NULL,remaining?AV_LOG_ERROR:AV_LOG_DEBUG,"Truncating packet of size %d to %"PRId64"\n",(int)old,(int64_t)n);return true;
}
bool ff_vive_buf_probe_drop(uint64_t ref){av_freep(buf_job(ref)->probe);return true;}
bool ff_vive_buf_probe_grow(uint64_t ref,uint64_t n)
{
    uint8_t **p=buf_job(ref)->probe;*p=av_realloc_f(*p,1,n);return *p!=NULL;
}
bool ff_vive_buf_probe_copy(uint64_t ref,uint64_t dest,uint64_t src,uint64_t n)
{
    BufferIO *op=buf_job(ref);memcpy(*op->probe+dest,op->s->buffer+src,n);return true;
}
bool ff_vive_buf_probe_install(uint64_t ref,uint64_t cap,uint64_t size)
{
    BufferIO *op=buf_job(ref);AVIOContext *s=op->s;av_free(s->buffer);s->buffer=*op->probe;
    s->buf_ptr=s->buffer;s->buffer_size=cap;s->buf_end=s->buffer+size;s->pos=size;s->eof_reached=0;return true;
}
bool ff_vive_buf_sum_init(uint64_t ref,uint64_t enabled,uint64_t value)
{
    AVIOContext *s=buf_context(ref);if(enabled){s->checksum=value;s->checksum_ptr=s->buf_ptr;}return true;
}
bool ff_vive_buf_sum_finish(uint64_t ref,uint64_t *value)
{
    AVIOContext *s=buf_context(ref);
    s->checksum=s->update_checksum(s->checksum,s->checksum_ptr,s->buf_ptr-s->checksum_ptr);
    s->update_checksum=NULL;*value=s->checksum;return true;
}
bool ff_vive_buf_init_fields(uint64_t ref,uint64_t write,uint64_t seekable,uint64_t pos,uint64_t end,uint64_t threshold)
{
    AVIOContext *s=buf_context(ref);FFIOContext *ctx=ffiocontext(s);
    s->buf_ptr=s->buf_ptr_max=s->buffer;s->buf_end=s->buffer+end;s->write_flag=!!write;s->seekable=seekable?AVIO_SEEKABLE_NORMAL:0;
    s->pos=(int64_t)pos;ctx->orig_buffer_size=s->buffer_size;ctx->short_seek_threshold=threshold;
    ctx->current_type=AVIO_DATA_MARKER_UNKNOWN;ctx->last_time=AV_NOPTS_VALUE;return true;
}
bool ff_vive_buf_packet(uint64_t ref,uint64_t *size){AVIOContext *s=buf_context(ref);*size=s->max_packet_size?s->max_packet_size:IO_BUFFER_SIZE;return true;}
bool ff_vive_buf_can_seek(uint64_t ref,uint64_t *yes){*yes=buf_context(ref)->seekable;return true;}

void ffio_init_context(FFIOContext *ctx,unsigned char *buffer,int size,int write,void *opaque,
                       int (*read)(void *,uint8_t *,int),int(*output)(void *,const uint8_t *,int),
                       int64_t (*seek)(void *,int64_t,int))
{
    memset(ctx,0,sizeof(*ctx));
    AVIOContext *s=&ctx->pub;BufferIO op={.s=s};
    s->buffer=buffer;s->buffer_size=size;s->opaque=opaque;s->read_packet=read;s->write_packet=output;s->seek=seek;
    vive_avio_buf_init((uintptr_t)&op,size,write,read!=NULL,seek!=NULL,SHORT_SEEK_THRESHOLD);
}
static int set_buf_size(AVIOContext *s,int n)
{
    BufferIO op={.s=s};uint64_t ret;return vive_avio_buf_grow((uintptr_t)&op,n,1,&ret)?(int)ret:AVERROR_BUG;
}
int ffio_realloc_buf(AVIOContext *s,int n)
{
    BufferIO op={.s=s};uint64_t ret;return vive_avio_buf_grow((uintptr_t)&op,n,0,&ret)?(int)ret:AVERROR_BUG;
}
int ffio_ensure_seekback(AVIOContext *s,int64_t n)
{
    BufferIO op={.s=s};uint64_t ret;return vive_avio_buf_seekback((uintptr_t)&op,n,&ret)?(int)ret:AVERROR_BUG;
}
int ffio_limit(AVIOContext *s,int n)
{
    BufferIO op={.s=s};uint64_t ret;return vive_avio_buf_limit((uintptr_t)&op,n,&ret)?(int)ret:AVERROR_BUG;
}
int ffio_rewind_with_probe_data(AVIOContext *s,uint8_t **data,int n)
{
    BufferIO op={.s=s,.probe=data};uint64_t ret;return vive_avio_buf_rewind((uintptr_t)&op,n,&ret)?(int)ret:AVERROR_BUG;
}
unsigned long ffio_get_checksum(AVIOContext *s)
{
    BufferIO op={.s=s};uint64_t rc;return vive_avio_buf_checksum((uintptr_t)&op,0,0,0,&rc)?(unsigned long)rc:0;
}
void ffio_init_checksum(AVIOContext *s,unsigned long(*fn)(unsigned long,const uint8_t*,unsigned),unsigned long sum)
{
    BufferIO op={.s=s};uint64_t rc;s->update_checksum=fn;vive_avio_buf_checksum((uintptr_t)&op,1,fn!=NULL,sum,&rc);
}
