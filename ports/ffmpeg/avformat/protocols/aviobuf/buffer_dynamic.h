/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct DynamicIO {
    DynBuffer *d;
    AVIOContext *s, **slot;
    uint8_t **out;
    const uint8_t *data;
    int size;
} DynamicIO;

static DynamicIO *dyn_job(uint64_t ref) { return (DynamicIO *)(uintptr_t)ref; }
static int dyn_buf_write(void *opaque,const uint8_t *data,int n);
static int dyn_packet_buf_write(void *opaque,const uint8_t *data,int n);
static int null_buf_write(void *opaque,const uint8_t *data,int n);
static int64_t dyn_buf_seek(void *opaque,int64_t offset,int whence);

bool ff_vive_dyn_state(uint64_t ref,uint64_t *pos,uint64_t *size,uint64_t *cap)
{
    DynBuffer *d=dyn_job(ref)->d;*pos=d->pos;*size=d->size;*cap=d->allocated_size;return true;
}
bool ff_vive_dyn_progress(uint64_t ref,uint64_t pos,uint64_t size)
{
    DynBuffer *d=dyn_job(ref)->d;d->pos=pos;d->size=size;return true;
}
bool ff_vive_dyn_position(uint64_t ref,uint64_t pos){dyn_job(ref)->d->pos=pos;return true;}
bool ff_vive_dyn_grow(uint64_t ref,uint64_t size,uint64_t *rc)
{
    DynBuffer *d=dyn_job(ref)->d;int status=av_reallocp(&d->buffer,size);
    d->allocated_size=status<0?0:size;if(status<0)d->size=0;*rc=status;return true;
}
bool ff_vive_dyn_copy(uint64_t ref,uint64_t at,uint64_t n,uint64_t header)
{
    DynamicIO *op=dyn_job(ref);
    if(header)AV_WB32(op->d->buffer+at,op->size);
    else if(n)memcpy(op->d->buffer+at,op->data,n);
    return true;
}
bool ff_vive_dyn_create(uint64_t ref,uint64_t packet,uint64_t buffering,uint64_t null,uint64_t *rc)
{
    struct { FFIOContext io; DynBuffer d; } *owner;
    if(buffering>SIZE_MAX-sizeof(*owner)){*rc=AVERROR(ERANGE);return true;}
    owner=av_mallocz(sizeof(*owner)+buffering);
    if(!owner){*rc=AVERROR(ENOMEM);return true;}
    owner->d.io_buffer_size=buffering;
    ffio_init_context(&owner->io,owner->d.io_buffer,buffering,1,&owner->d,NULL,
                      null?null_buf_write:packet?dyn_packet_buf_write:dyn_buf_write,packet?NULL:dyn_buf_seek);
    *dyn_job(ref)->slot=&owner->io.pub;owner->io.pub.max_packet_size=packet;*rc=0;return true;
}
bool ff_vive_dyn_window(uint64_t ref,uint64_t *err,uint64_t *size,uint64_t *at,uint64_t *high,uint64_t *packet)
{
    DynamicIO *op=dyn_job(ref);*err=op->s->error;*size=op->d->size;
    *at=op->s->buf_ptr-op->s->buffer;*high=op->s->buf_ptr_max-op->s->buffer;*packet=op->s->max_packet_size;return true;
}
bool ff_vive_dyn_expose(uint64_t ref,uint64_t internal){DynamicIO *op=dyn_job(ref);*op->out=internal?op->d->io_buffer:op->d->buffer;return true;}
bool ff_vive_dyn_flush(uint64_t ref){avio_flush(dyn_job(ref)->s);return true;}
bool ff_vive_dyn_pad(uint64_t ref,uint64_t size){ffio_fill(dyn_job(ref)->s,0,size);return true;}
bool ff_vive_dyn_free(uint64_t ref,uint64_t discard)
{
    DynamicIO *op=dyn_job(ref);if(discard)av_freep(&op->d->buffer);
    avio_context_free(op->slot?op->slot:&op->s);return true;
}
bool ff_vive_dyn_reset(uint64_t ref)
{
    DynamicIO *op=dyn_job(ref);AVIOContext *s=op->s;DynBuffer *d=op->d;
    int packet=s->max_packet_size;
    ffio_init_context(ffiocontext(s),d->io_buffer,d->io_buffer_size,1,d,NULL,s->write_packet,s->seek);
    s->max_packet_size=packet;return true;
}
static int dyn_write(void *opaque,const uint8_t *data,int n,int packet,int null)
{
    DynamicIO op={.d=opaque,.data=data,.size=n};uint64_t rc;
    return vive_avio_dyn_write((uintptr_t)&op,n,packet,null,&rc)?(int)rc:AVERROR_BUG;
}
static int dyn_buf_write(void *d,const uint8_t *p,int n){return dyn_write(d,p,n,0,0);}
static int dyn_packet_buf_write(void *d,const uint8_t *p,int n){return dyn_write(d,p,n,1,0);}
static int null_buf_write(void *d,const uint8_t *p,int n){return dyn_write(d,p,n,0,1);}
static int64_t dyn_buf_seek(void *opaque,int64_t offset,int whence)
{
    DynamicIO op={.d=opaque};uint64_t rc;return vive_avio_dyn_seek((uintptr_t)&op,offset,whence,&rc)?(int64_t)rc:AVERROR_BUG;
}
static int dyn_open(AVIOContext **s,int packet,int n,int null)
{
    DynamicIO op={.slot=s};uint64_t rc;return vive_avio_dyn_open((uintptr_t)&op,packet,n,null,&rc)?(int)rc:AVERROR_BUG;
}
int avio_open_dyn_buf(AVIOContext **s){return dyn_open(s,0,0,0);}
int ffio_open_dyn_packet_buf(AVIOContext **s,int n){return dyn_open(s,1,n,0);}
int ffio_open_null_buf(AVIOContext **s){return dyn_open(s,0,0,1);}
static int dyn_finish(AVIOContext *s,AVIOContext **slot,uint8_t **out,int mode)
{
    if(!s){if(out)*out=NULL;return 0;}
    DynamicIO op={.d=s->opaque,.s=s,.slot=slot,.out=out};uint64_t rc;
    return vive_avio_dyn_finish((uintptr_t)&op,mode,AV_INPUT_BUFFER_PADDING_SIZE,&rc)?(int)rc:AVERROR_BUG;
}
int avio_get_dyn_buf(AVIOContext *s,uint8_t **out){return dyn_finish(s,NULL,out,0);}
int avio_close_dyn_buf(AVIOContext *s,uint8_t **out){return dyn_finish(s,NULL,out,1);}
int ffio_close_null_buf(AVIOContext *s){return dyn_finish(s,NULL,NULL,2);}
void ffio_free_dyn_buf(AVIOContext **s){dyn_finish(*s,s,NULL,3);}
void ffio_reset_dyn_buf(AVIOContext *s){DynamicIO op={.s=s,.d=s->opaque};vive_avio_dyn_restart((uintptr_t)&op);}
