/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVIOBUF_LOCAL
#include VIVE_AVIOBUF_LOCAL
#else
#include <vive_aviobuf.h>
#include "value-results/vive_avio_window_prefix.h"
#include "value-results/vive_avio_buffered_word.h"
#endif
typedef struct BufferIO {
    AVIOContext *s;
    const uint8_t *src;
    uint8_t *dst;
    int byte;
    uint8_t *allocated;
    uint8_t **probe;
    AVBPrint *print;
    const char *const *strings;
    AVDictionary **opts;
    uint8_t *option_value;
    const uint8_t **borrow;
} BufferIO;

static BufferIO *buf_job(uint64_t ref) { return (BufferIO *)(uintptr_t)ref; }
static AVIOContext *buf_context(uint64_t ref) { return buf_job(ref)->s; }
/* The public high-water pointer can be irrelevant (and stale) after a read
 * buffer replacement. Transport its stored address without dereferencing it. */
static uint64_t buf_offset(AVIOContext *s, const uint8_t *p)
{
    return (uintptr_t)p - (uintptr_t)s->buffer;
}
bool ff_vive_io_window(uint64_t ref,uint64_t *at,uint64_t *end,uint64_t *high,uint64_t *cap)
{
    AVIOContext *s=buf_context(ref);
    *at=buf_offset(s,s->buf_ptr); *end=buf_offset(s,s->buf_end);
    *high=buf_offset(s,s->buf_ptr_max); *cap=s->buffer_size; return true;
}
bool ff_vive_io_mode(uint64_t ref,uint64_t *writing,uint64_t *direct,uint64_t *reader,uint64_t *marker,uint64_t *sum)
{
    AVIOContext *s=buf_context(ref);
    *writing=s->write_flag;*direct=s->direct;*reader=s->read_packet!=NULL;*marker=s->write_data_type!=NULL;*sum=s->update_checksum!=NULL;
    return true;
}
bool ff_vive_io_status(uint64_t ref,uint64_t *pos,uint64_t *eof,uint64_t *error)
{
    AVIOContext *s=buf_context(ref);*pos=s->pos;*eof=s->eof_reached;*error=s->error;return true;
}
bool ff_vive_io_packet(uint64_t ref,uint64_t *preferred,uint64_t *original)
{
    AVIOContext *s=buf_context(ref);*preferred=s->max_packet_size?s->max_packet_size:IO_BUFFER_SIZE;
    *original=ffiocontext(s)->orig_buffer_size;return true;
}
bool ff_vive_io_output_meta(uint64_t ref,uint64_t *type,uint64_t *time,uint64_t *ignore,uint64_t *packet)
{
    AVIOContext *s=buf_context(ref);FFIOContext *ctx=ffiocontext(s);
    *type=ctx->current_type;*time=ctx->last_time;*ignore=s->ignore_boundary_point;*packet=s->min_packet_size;return true;
}
bool ff_vive_io_set_meta(uint64_t ref,uint64_t type,uint64_t time)
{
    FFIOContext *ctx=ffiocontext(buf_context(ref));ctx->current_type=type;ctx->last_time=time;return true;
}
bool ff_vive_io_ptrs(uint64_t ref,uint64_t at,uint64_t end,uint64_t high)
{
    AVIOContext *s=buf_context(ref);
    s->buf_ptr=s->buffer+at;s->buf_end=s->buffer+end;s->buf_ptr_max=(uint8_t *)((uintptr_t)s->buffer+high);return true;
}
bool ff_vive_io_out(uint64_t ref,uint64_t internal,uint64_t at,uint64_t count,uint64_t *rc)
{
    BufferIO *op=buf_job(ref); AVIOContext *s=op->s;FFIOContext *ctx=ffiocontext(s);
    const uint8_t *src=(internal?s->buffer:op->src)+at;
    *rc=s->write_data_type?s->write_data_type(s->opaque,src,count,ctx->current_type,ctx->last_time):
        s->write_packet?s->write_packet(s->opaque,src,count):0;
    return true;
}
bool ff_vive_io_out_result(uint64_t ref,uint64_t attempted,uint64_t rc,uint64_t count,uint64_t type)
{
    AVIOContext *s=buf_context(ref);FFIOContext *ctx=ffiocontext(s);
    if(attempted) {
        if((int)rc<0) s->error=(int)rc;
        else {
            ctx->bytes_written+=count;s->bytes_written=ctx->bytes_written;
            ctx->written_output_size=FFMAX(ctx->written_output_size,s->pos+(int64_t)count);
        }
    }
    ctx->current_type=type;ctx->last_time=AV_NOPTS_VALUE;ctx->writeout_count++;s->pos+=count;
    return true;
}
bool ff_vive_io_checksum_span(uint64_t ref,uint64_t end,uint64_t next)
{
    AVIOContext *s=buf_context(ref);uint8_t *stop=s->buffer+end;
    if(s->write_flag || stop>s->checksum_ptr)
        s->checksum=s->update_checksum(s->checksum,s->checksum_ptr,stop-s->checksum_ptr);
    s->checksum_ptr=s->buffer+next;return true;
}
bool ff_vive_io_restore(uint64_t ref,uint64_t size)
{
    AVIOContext *s=buf_context(ref);
    if(set_buf_size(s,size)<0) av_log(s,AV_LOG_WARNING,"Failed to decrease buffer size\n");
    s->checksum_ptr=s->buffer;return true;
}
bool ff_vive_io_in(uint64_t ref,uint64_t internal,uint64_t at,uint64_t count,uint64_t *rc)
{
    BufferIO *op=buf_job(ref);AVIOContext *s=op->s;
    *rc=s->read_packet?s->read_packet(s->opaque,(internal?s->buffer:op->dst)+at,count):AVERROR(EINVAL);
    return true;
}
bool ff_vive_io_in_result(uint64_t ref,uint64_t at,uint64_t count,uint64_t direct,uint64_t eof)
{
    AVIOContext *s=buf_context(ref);FFIOContext *ctx=ffiocontext(s);
    if((int)count<0) {
        s->eof_reached=1;
        if(count!=eof)s->error=(int)count;
    } else {
        s->pos+=count;s->buf_ptr=s->buffer+at;
        s->buf_end=s->buf_ptr+(direct?0:count);
        ctx->bytes_read+=count;s->bytes_read=ctx->bytes_read;
    }
    return true;
}
bool ff_vive_io_byte(uint64_t ref,uint64_t at,uint64_t *b) { *b=buf_context(ref)->buffer[at];return true; }
bool ff_vive_io_take(uint64_t ref,uint64_t at,uint64_t dst,uint64_t n)
{
    BufferIO *op=buf_job(ref);memcpy(op->dst+dst,op->s->buffer+at,n);return true;
}
bool ff_vive_io_put(uint64_t ref,uint64_t dst,uint64_t src,uint64_t n,uint64_t fill)
{
    BufferIO *op=buf_job(ref);
    if(fill) memset(op->s->buffer+dst,op->byte,n); else memcpy(op->s->buffer+dst,op->src+src,n);
    return true;
}
bool ff_vive_io_eof(uint64_t ref,uint64_t flag) { buf_context(ref)->eof_reached=flag;return true; }
bool ff_vive_io_seek_api(uint64_t ref,uint64_t offset,uint64_t whence,uint64_t *rc)
{
    *rc=avio_seek(buf_context(ref),(int64_t)offset,whence);return true;
}
bool ff_vive_io_error(uint64_t kind,uint64_t *rc)
{
    static const int values[]={AVERROR_EOF,AVERROR(EINVAL),AVERROR(ENOSYS),AVERROR(EPIPE),AVERROR(ENOMEM),
                               AVERROR_INVALIDDATA,AVERROR(ERANGE),AVERROR(EIO)};
    *rc=values[kind];return true;
}
bool ff_vive_io_partial(uint64_t ref,uint64_t size,uint64_t *rc)
{
    BufferIO *op=buf_job(ref);AVIOContext *s=op->s;int ret=s->read_packet(s->opaque,op->dst,size);
    if(ret>0)s->pos+=ret;*rc=ret;return true;
}
bool ff_vive_io_seekable(uint64_t ref,uint64_t *callback,uint64_t *enabled)
{
    AVIOContext *s=buf_context(ref);*callback=s->seek!=NULL;*enabled=s->seekable&AVIO_SEEKABLE_NORMAL;return true;
}
bool ff_vive_io_short_seek(uint64_t ref,uint64_t *amount)
{
    AVIOContext *s=buf_context(ref);FFIOContext *ctx=ffiocontext(s);
    int n=ctx->short_seek_threshold;
    if(ctx->short_seek_get) {int k=ctx->short_seek_get(s->opaque);n=FFMAX(n,k);}
    *amount=n; return true;
}
bool ff_vive_io_seek(uint64_t ref,uint64_t pos,uint64_t whence,uint64_t *rc)
{
    AVIOContext *s=buf_context(ref);*rc=s->seek(s->opaque,(int64_t)pos,whence);return true;
}
bool ff_vive_io_set_pos(uint64_t ref,uint64_t pos,uint64_t final)
{
    AVIOContext *s=buf_context(ref);
    if(final) {
        ffiocontext(s)->seek_count++;
        s->checksum_ptr=s->buf_ptr_max=s->buffer;
    }
    if(!s->write_flag)s->buf_end=s->buffer;
    s->buf_ptr=s->buffer;s->pos=(int64_t)pos;s->eof_reached=0;return true;
}
bool ff_vive_io_output_size(uint64_t ref,uint64_t *size) { *size=ffiocontext(buf_context(ref))->written_output_size;return true; }

void avio_flush(AVIOContext *s) { BufferIO op={.s=s};vive_url_buf_flush((uintptr_t)&op); }
void ffio_fill(AVIOContext *s,int b,int64_t count) { BufferIO op={.s=s,.byte=b};vive_url_buf_write((uintptr_t)&op,count,1); }
static av_noinline void write_across_buffers(AVIOContext *s,const uint8_t *src,int n)
{
    BufferIO op={.s=s,.src=src};
    vive_url_buf_write((uintptr_t)&op,n,0);
}
void avio_write(AVIOContext *s,const uint8_t *src,int n)
{
    struct vive_avio_window_prefix_result window =
        vive_avio_window_prefix(s->buf_end-s->buf_ptr,n,1,s->write_flag,s->direct,s->update_checksum!=NULL);
    if (window.ok && window.out_moved) {
        memcpy(s->buf_ptr,src,window.out_moved);
        s->buf_ptr+=window.out_moved;
        return;
    }
    write_across_buffers(s,src,n);
}
int64_t avio_seek(AVIOContext *s,int64_t offset,int whence)
{
    if(!s)return AVERROR(EINVAL);
    BufferIO op={.s=s};uint64_t rc;return vive_url_buf_seek((uintptr_t)&op,offset,whence,&rc)?(int64_t)rc:AVERROR_BUG;
}
int64_t avio_skip(AVIOContext *s,int64_t offset) { return avio_seek(s,offset,SEEK_CUR); }
int64_t avio_size(AVIOContext *s)
{
    if(!s)return AVERROR(EINVAL);
    BufferIO op={.s=s};uint64_t rc;return vive_url_buf_size((uintptr_t)&op,&rc)?(int64_t)rc:AVERROR_BUG;
}
int avio_feof(AVIOContext *s)
{
    if(!s)return 0;
    BufferIO op={.s=s};uint64_t rc;return vive_url_buf_feof((uintptr_t)&op,&rc)?(int)rc:0;
}
static av_noinline int read_across_buffers(AVIOContext *s,uint8_t *dst,int n)
{
    BufferIO op={.s=s,.dst=dst};uint64_t rc;
    return vive_url_buf_read((uintptr_t)&op,n,0,&rc)?(int)rc:AVERROR_BUG;
}
int avio_read(AVIOContext *s,uint8_t *dst,int n)
{
    struct vive_avio_window_prefix_result window =
        vive_avio_window_prefix(s->buf_end-s->buf_ptr,n,0,s->write_flag,s->direct,s->update_checksum!=NULL);
    if (window.ok && window.out_moved) {
        memcpy(dst,s->buf_ptr,window.out_moved);
        s->buf_ptr+=window.out_moved;
        return window.out_moved;
    }
    return read_across_buffers(s,dst,n);
}
int avio_read_partial(AVIOContext *s,uint8_t *dst,int n)
{
    BufferIO op={.s=s,.dst=dst};uint64_t rc;return vive_url_buf_read((uintptr_t)&op,n,1,&rc)?(int)rc:AVERROR_BUG;
}
void avio_write_marker(AVIOContext *s,int64_t time,enum AVIODataMarkerType type)
{
    BufferIO op={.s=s};vive_url_buf_marker((uintptr_t)&op,time,type);
}
