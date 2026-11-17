/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avio.h"
#include "libavformat/internal.h"
#include "libavformat/avio_internal.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"
#include "libavutil/bprint.h"
#include "libavutil/log.h"

typedef struct Device {
    uint8_t bytes[3072];
    int pos, length, chunk, reads, writes, seeks, fail_read, fail_write, reject_size;
    AVIOContext *reconfigure;
} Device;

static unsigned long checksum(unsigned long, const uint8_t *, unsigned);

static int read_packet(void *opaque,uint8_t *dst,int n)
{
    Device *d=opaque;
    int ret=d->reads++==d->fail_read ? AVERROR(EIO) : d->pos>=d->length ? AVERROR_EOF :
            FFMIN(n,FFMIN(d->chunk,d->length-d->pos));
    if (d->reconfigure && d->reads == 1) {
        d->reconfigure->direct = 0;
        ffio_init_checksum(d->reconfigure, checksum, 1);
    }
    printf(" r(%d,%d,%d)",d->pos,n,ret);
    if(ret>0){memcpy(dst,d->bytes+d->pos,ret);d->pos+=ret;}
    return ret;
}
static int write_packet(void *opaque,const uint8_t *src,int n)
{
    Device *d=opaque;
    int ret=d->writes++==d->fail_write?AVERROR(ENOSPC):
            d->pos+n>(int)sizeof(d->bytes)?AVERROR(EFBIG):n;
    printf(" w(%d,%d,%d)",d->pos,n,ret);
    if(ret>0){memcpy(d->bytes+d->pos,src,n);d->pos+=n;d->length=FFMAX(d->length,d->pos);}
    return ret;
}
static int marker_packet(void *opaque,const uint8_t *src,int n,enum AVIODataMarkerType marker,int64_t time)
{
    Device *d = opaque;
    if (d->reconfigure && d->writes == 0) {
        FFIOContext *ctx = ffiocontext(d->reconfigure);
        ctx->current_type = AVIO_DATA_MARKER_TRAILER;
        d->reconfigure->update_checksum = checksum;
        d->reconfigure->checksum_ptr = d->reconfigure->buffer;
    }
    printf(" m(%d,%"PRId64")",marker,time);return write_packet(opaque,src,n);
}
static int64_t seek_packet(void *opaque,int64_t off,int origin)
{
    Device *d=opaque;d->seeks++;
    int64_t ret=origin==AVSEEK_SIZE?(d->reject_size?AVERROR(ENOSYS):d->length):
                origin==SEEK_END?d->length+off:origin==SEEK_CUR?d->pos+off:off;
    if(origin!=AVSEEK_SIZE && (ret<0 || ret>(int)sizeof(d->bytes)))ret=AVERROR(EINVAL);
    printf(" s(%"PRId64",%d,%"PRId64")",off,origin,ret);
    if(origin!=AVSEEK_SIZE && ret>=0)d->pos=ret;
    return ret;
}
static int64_t seek_time(void *opaque,int stream,int64_t time,int flags)
{
    Device *d=opaque;printf(" t(%d,%"PRId64",%d)",stream,time,flags);d->pos=37;return time;
}
static int short_seek(void *opaque) {printf(" short");return 13;}
static unsigned long checksum(unsigned long seed,const uint8_t *buf,unsigned n)
{
    unsigned long h=seed;
    for(unsigned i=0;i<n;i++)h=(h*33+buf[i])&0xffffffffUL;
    printf(" crc(%u,%lu)",n,h);return h;
}
static void state(AVIOContext *s)
{
    FFIOContext *c=ffiocontext(s);
    printf(" |%td,%td,%"PRId64",%d,%d,%"PRId64",%"PRId64",%d,%d,%d\n",s->buf_ptr-s->buffer,
           s->buf_end-s->buffer,s->pos,s->error,s->eof_reached,c->bytes_read,c->bytes_written,c->seek_count,
           c->writeout_count,c->current_type);
}
static void hex(const uint8_t *p,int n)
{
    for(int i=0;i<n;i++)printf("%02x",p[i]);
}
static void input(int cap,int chunk,int direct,int has_seek,int fault)
{
    Device d={.length=137,.chunk=chunk,.fail_read=fault,.fail_write=-1,.reject_size=1};
    for(int i=0;i<d.length;i++)d.bytes[i]=(uint8_t)(i*37+11);
    AVIOContext *s=avio_alloc_context(av_malloc(cap),cap,0,&d,read_packet,NULL,has_seek?seek_packet:NULL);
    s->direct=direct;s->max_packet_size=5;
    ffiocontext(s)->short_seek_threshold=7;ffiocontext(s)->short_seek_get=short_seek;
    printf("reader %d %d %d %d %d\n",cap,chunk,direct,has_seek,fault);
    uint8_t tmp[200];const uint8_t *p;
    int amounts[]={0,1,7,13,33,60,90};
    for(int i=0;i<7;i++){
        if(i==3){printf(" seek=%"PRId64,avio_seek(s,-2,SEEK_CUR));state(s);}
        if(i==4)ffio_init_checksum(s,checksum,19);
        int n=i%3==0?avio_read_partial(s,tmp,amounts[i]):i%3==1?avio_read(s,tmp,amounts[i]):
              ffio_read_indirect(s,tmp,amounts[i],&p);
        printf(" bytes %d ",n);hex(i%3==2?p:tmp,n>0?n:0);state(s);
        if(i==4)printf(" csum=%lu\n",ffio_get_checksum(s));
    }
    printf(" end=%d",avio_feof(s));state(s);
    printf(" size=%"PRId64,avio_size(s));state(s);
    printf(" abs=%"PRId64,avio_seek(s,22,SEEK_SET));state(s);
    printf(" word=%u",avio_rl24(s));state(s);
    printf(" neg=%"PRId64,avio_seek(s,-1000,SEEK_CUR));state(s);
    if(has_seek){s->read_seek=seek_time;printf(" time=%"PRId64,avio_seek_time(s,1,31,0));state(s);}
    av_freep(&s->buffer);avio_context_free(&s);
}
static void output(int cap,int direct,int typed,int fault)
{
    Device d={.fail_write=fault,.fail_read=-1};uint8_t src[41];
    for(int i=0;i<41;i++)src[i]=(uint8_t)(i*13);
    AVIOContext *s=avio_alloc_context(av_malloc(cap),cap,1,&d,NULL,write_packet,seek_packet);
    s->direct=direct;s->min_packet_size=4;s->write_data_type=typed?marker_packet:NULL;
    printf("writer %d %d %d %d\n",cap,direct,typed,fault);
    avio_write_marker(s,5,AVIO_DATA_MARKER_HEADER);avio_wb32(s,0x12345678);state(s);
    avio_write(s,src,15);state(s);
    printf(" back=%"PRId64,avio_seek(s,-3,SEEK_CUR));state(s);
    avio_w8(s,0xfc);avio_flush(s);state(s);
    avio_write_marker(s,9,AVIO_DATA_MARKER_SYNC_POINT);
    ffio_init_checksum(s,checksum,41);
    ffio_fill(s,0x55,23);state(s);printf(" checksum %lu\n",ffio_get_checksum(s));
    avio_write_marker(s,17,AVIO_DATA_MARKER_BOUNDARY_POINT);
    avio_write(s,src,sizeof(src));avio_write_marker(s,19,AVIO_DATA_MARKER_FLUSH_POINT);state(s);
    avio_write_marker(s,21,AVIO_DATA_MARKER_TRAILER);avio_flush(s);state(s);
    printf(" disk %d ",d.length);hex(d.bytes,d.length);puts("");
    av_freep(&s->buffer);avio_context_free(&s);
}
static void dynamic(void)
{
    uint8_t input[1051]; for(size_t i=0;i<sizeof(input);i++)input[i]=(uint8_t)(i*91+13);
    for(int packet=0;packet<2;packet++){
        AVIOContext *s=NULL;uint8_t *out=NULL;
        int err=packet?ffio_open_dyn_packet_buf(&s,17):avio_open_dyn_buf(&s);
        printf("dyn%d %d\n",packet,err);
        for(int j=0;j<3;j++){
            int n=(int[]){7,33,1051}[j];avio_write(s,input,n);
            int used=avio_get_dyn_buf(s,&out);printf(" get %d ",used);hex(out,FFMIN(used,18));puts("");
            if(!packet && j==1){printf(" s=%"PRId64"\n",avio_seek(s,3,SEEK_SET));avio_w8(s,77);}
        }
        if(packet){ffio_reset_dyn_buf(s);avio_write(s,input,23);}
        int size=avio_close_dyn_buf(s,&out);
        printf(" close %d ",size);hex(out,FFMIN(size,24));if(!packet&&size>0)hex(out+size,16);puts("");av_free(out);
    }
    AVIOContext *s=NULL;ffio_open_null_buf(&s);avio_write(s,input,1051);avio_flush(s);
    printf("null tell %"PRId64"\n",avio_tell(s));printf("null size %d\n",ffio_close_null_buf(s));
    for(int i=0;i<4;i++){
        avio_open_dyn_buf(&s);avio_write(s,input,i*13);ffio_free_dyn_buf(&s);printf("released %d\n",s==NULL);
    }
}
static void wire_formats(void)
{
    uint8_t buffer[512];uint64_t words[]={0,1,127,128,0x12345678,0xabcdef0123456789ull};
    for(unsigned i=0;i<FF_ARRAY_ELEMS(words);i++){
        FFIOContext out,in;memset(buffer,0x3a,sizeof(buffer));ffio_init_write_context(&out,buffer,sizeof(buffer));
        AVIOContext *s=&out.pub;uint64_t v=words[i];
        avio_wb16(s,v);avio_wl16(s,v);avio_wb24(s,v);avio_wl24(s,v);avio_wb32(s,v);avio_wl32(s,v);
        avio_wb64(s,v);avio_wl64(s,v);ffio_write_leb(s,v);ffio_init_read_context(&in,buffer,avio_tell(s));s=&in.pub;
        uint64_t values[9];values[0]=avio_rb16(s);values[1]=avio_rl16(s);values[2]=avio_rb24(s);values[3]=avio_rl24(s);
        values[4]=avio_rb32(s);values[5]=avio_rl32(s);values[6]=avio_rb64(s);values[7]=avio_rl64(s);values[8]=ffio_read_leb(s);
        printf("wire");for(int j=0;j<9;j++)printf(" %"PRIx64,values[j]);state(s);
    }
    static const char *const inputs[]={"","ascii","\xe2\x82\xac\xf0\x9f\xa6\x8a","\x80" "A","\xf0\x9f",
                                        "\xf9\x80\x80\x80\x80","\xc0\x80" "B","\xed\xa0\x80" "C"};
    for(int big=0;big<2;big++)for(unsigned i=0;i<FF_ARRAY_ELEMS(inputs);i++){
        FFIOContext out;ffio_init_write_context(&out,buffer,sizeof(buffer));int status=big?avio_put_str16be(&out.pub,inputs[i]):avio_put_str16le(&out.pub,inputs[i]);
        int len=avio_tell(&out.pub);printf("u16 %d %u %d ",big,i,status);hex(buffer,len);puts("");
        for(int cap=1;cap<9;cap+=2)for(int limit=1;limit<=len+1;limit+=2){
            FFIOContext in;char dest[11];memset(dest,0x55,sizeof(dest));ffio_init_read_context(&in,buffer,len);
            int n=big?avio_get_str16be(&in.pub,limit,dest,cap):avio_get_str16le(&in.pub,limit,dest,cap);
            printf(" str %d %d %d ",cap,limit,n);hex((uint8_t *)dest,cap+1);state(&in.pub);
        }
    }
}
static void strings(void)
{
    uint8_t input[2307];
    for(size_t i=0;i<sizeof(input);i++)input[i]='a'+(i%26);
    memcpy(input,"a \rX\r\nB\n\rC\0D",13);
    for(int mode=0;mode<4;mode++)for(int cap=1;cap<=9;cap+=4){
        FFIOContext in;ffio_init_read_context(&in,input,sizeof(input));AVIOContext *s=&in.pub;
        for(int i=0;i<4;i++){
            char tmp[16];memset(tmp,0x55,sizeof(tmp));int n;
            if(mode==0)n=ff_get_line(s,tmp,cap);else if(mode==1)n=ff_get_chomp_line(s,tmp,cap);
            else n=avio_get_str(s,mode==2?2:11,tmp,cap);
            printf("txt %d %d %d ",mode,cap,n);hex((uint8_t *)tmp,cap+1);state(s);
        }
    }
    for(int line=0;line<2;line++)for(int bounded=0;bounded<2;bounded++){
        FFIOContext in;ffio_init_read_context(&in,input,sizeof(input));AVBPrint bp;av_bprint_init(&bp,1,bounded?7:AV_BPRINT_SIZE_UNLIMITED);
        av_bprintf(&bp,"old");
        for(int i=0;i<5;i++){
            int64_t n=line?ff_read_line_to_bprint_overwrite(&in.pub,&bp):
                           ff_read_string_to_bprint_overwrite(&in.pub,&bp,(int[]){0,4,12,1299,-1}[i]);
            printf("bp %"PRId64" %u ",n,bp.len);hex((uint8_t *)bp.str,FFMIN((unsigned)strlen(bp.str),16));state(&in.pub);
        }
        av_bprint_finalize(&bp,NULL);
    }
    for(int i=0;i<4;i++){
        FFIOContext in;AVBPrint bp;ffio_init_read_context(&in,input,sizeof(input));av_bprint_init(&bp,1,i?2048:3);
        int n=avio_read_to_bprint(&in.pub,&bp,(size_t[]){14,0,1025,2500}[i]);printf("bulk %d %u ",n,bp.len);
        hex((uint8_t *)bp.str,FFMIN(bp.len,(unsigned)strlen(bp.str)));state(&in.pub);av_bprint_finalize(&bp,NULL);
    }
    uint8_t *result;AVIOContext *s;avio_open_dyn_buf(&s);avio_put_str(s,NULL);avio_put_str(s,"word");
    avio_print_string_array(s,(const char *const[]){"aa","","b",NULL});
    int rc=avio_printf(s,"%s-%03d","item",10);
    ffio_write_lines(s,(const uint8_t *)"a\r\nb\n\rc",-1,(const uint8_t *)";");
    int n=avio_close_dyn_buf(s,&result);printf("print %d %d ",rc,n);hex(result,n);puts("");av_free(result);
}
static void storage(void)
{
    for(int write=0;write<2;write++){
        Device d={.length=80,.chunk=8,.fail_read=-1,.fail_write=-1};
        for(int i=0;i<80;i++)d.bytes[i]=(uint8_t)(i+17);
        AVIOContext *s=avio_alloc_context(av_malloc(8),8,write,&d,write?NULL:read_packet,write?write_packet:NULL,NULL);
        s->max_packet_size=4;
        if(write)avio_write(s,d.bytes,5);else avio_r8(s);
        for(int i=0;i<4;i++){
            int rc=ffio_realloc_buf(s,(int[]){-1,5,18,27}[i]);printf("grow %d %d %d ",write,rc,s->buffer_size);state(s);
        }
        if(!write){
            int sizes[]={2,20,33,INT_MAX};
            for(int i=0;i<4;i++){int rc=ffio_ensure_seekback(s,sizes[i]);printf("seekback %d %d ",rc,s->buffer_size);state(s);}
            for(int i=0;i<3;i++)avio_r8(s);
        }
        uint8_t *probe=av_memdup(d.bytes,18);
        int rc=ffio_rewind_with_probe_data(s,&probe,18);
        printf("rewind %d %d %d ",write,rc,s->buffer==probe);state(s);
        if(!rc){uint8_t dst[8];int n=avio_read(s,dst,8);hex(dst,n);puts("");}
        av_freep(&s->buffer);avio_context_free(&s);
    }
}

static void reconfigure_in_callback(void)
{
    Device dev = {.length=40,.chunk=3,.fail_read=-1,.fail_write=-1};
    for (int i=0;i<dev.length;i++) dev.bytes[i]=(uint8_t)(7*i+2);
    AVIOContext *s = avio_alloc_context(av_malloc(9),9,0,&dev,read_packet,NULL,NULL);
    dev.reconfigure=s; s->direct=1;
    uint8_t data[16];
    int n=avio_read(s,data,sizeof(data));
    printf("callback read %d ",n);hex(data,n);
    printf(" checksum %lu",ffio_get_checksum(s));state(s);
    av_freep(&s->buffer);avio_context_free(&s);
    s=avio_alloc_context(av_malloc(6),6,1,&dev,NULL,write_packet,NULL);
    dev.reconfigure=s; s->write_data_type=marker_packet; dev.pos=0;
    avio_write_marker(s,40,AVIO_DATA_MARKER_SYNC_POINT);
    avio_write(s,data,sizeof(data));avio_flush(s);
    printf("callback write checksum %lu",ffio_get_checksum(s));state(s);
    av_freep(&s->buffer);avio_context_free(&s);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for(int cap=5;cap<=33;cap+=14)for(int chunk=3;chunk<=19;chunk+=16)
        for(int direct=0;direct<2;direct++)for(int seek=0;seek<2;seek++)
            for(int fault=-1;fault<=2;fault+=3)input(cap,chunk,direct,seek,fault);
    for(int cap=5;cap<=19;cap+=14)for(int direct=0;direct<2;direct++)
        for(int typed=0;typed<2;typed++)for(int fault=-1;fault<=1;fault+=2)output(cap,direct,typed,fault);
    dynamic();wire_formats();strings();storage();reconfigure_in_callback();
    return 0;
}
