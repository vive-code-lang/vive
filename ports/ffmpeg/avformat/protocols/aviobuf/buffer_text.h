/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_bprint_clear(uint64_t ref){av_bprint_clear(buf_job(ref)->print);return true;}
bool ff_vive_bprint_append(uint64_t ref,const uint8_t *txt,size_t n){av_bprint_append_data(buf_job(ref)->print,(const char *)txt,n);return true;}
bool ff_vive_bprint_result(uint64_t ref,uint64_t *complete,uint64_t *size)
{
    AVBPrint *p=buf_job(ref)->print;*complete=av_bprint_is_complete(p);*size=p->len;return true;
}
bool ff_vive_bprint_read(uint64_t ref,uint8_t *dst,size_t n,uint64_t *read)
{
    *read=avio_read(buf_context(ref),dst,n);return true;
}
bool ff_vive_bprint_printf(uint64_t ref,uint64_t size)
{
    BufferIO *op=buf_job(ref);AVBPrint *p=op->print;
    avio_write(op->s,(const uint8_t *)p->str,size);
    return true;
}
bool ff_vive_bprint_set_error(uint64_t ref,uint64_t code){buf_context(ref)->error=(int)code;return true;}
static const char *buf_option(uint64_t n)
{
    static const char *const keys[]={"headers","user_agent","cookies","http_proxy","referer","rw_timeout","icy"};
    return keys[n];
}
bool ff_vive_buf_get_option(uint64_t ref,uint64_t key,uint64_t *found,uint64_t *used)
{
    BufferIO *op=buf_job(ref);op->option_value=NULL;
    *found=av_opt_get(op->s,buf_option(key),AV_OPT_SEARCH_CHILDREN,&op->option_value)>=0;
    *used=*found && *op->option_value;return true;
}
bool ff_vive_buf_set_option(uint64_t ref,uint64_t key,uint64_t *rc)
{
    BufferIO *op=buf_job(ref);*rc=av_dict_set(op->opts,buf_option(key),(char *)op->option_value,AV_DICT_DONT_STRDUP_VAL);
    op->option_value=NULL;return true;
}
bool ff_vive_buf_discard_option(uint64_t ref){av_freep(&buf_job(ref)->option_value);return true;}
bool ff_vive_buf_string_part(uint64_t ref,uint64_t i,uint64_t *present)
{
    BufferIO *op=buf_job(ref);const char *str=op->strings[i];*present=str!=NULL;
    if(str)avio_write(op->s,(const uint8_t *)str,strlen(str));return true;
}
bool ff_vive_buf_seek_time(uint64_t ref,uint64_t stream,uint64_t time,uint64_t flags,uint64_t *rc)
{
    AVIOContext *s=buf_context(ref);*rc=s->read_seek?s->read_seek(s->opaque,(int)stream,(int64_t)time,flags):AVERROR(ENOSYS);return true;
}
bool ff_vive_buf_seek_offset(uint64_t ref,uint64_t *pos)
{
    AVIOContext *s=buf_context(ref);*pos=s->seek(s->opaque,0,SEEK_CUR);return true;
}
bool ff_vive_buf_store_offset(uint64_t ref,uint64_t pos){buf_context(ref)->pos=(int64_t)pos;return true;}
bool ff_vive_buf_pause(uint64_t ref,uint64_t paused,uint64_t *rc)
{
    AVIOContext *s=buf_context(ref);*rc=s->read_pause?s->read_pause(s->opaque,(int)paused):AVERROR(ENOSYS);return true;
}
bool ff_vive_buf_borrow(uint64_t ref,uint64_t at){BufferIO *op=buf_job(ref);*op->borrow=op->s->buffer+at;return true;}
bool ff_vive_buf_cstring_length(uint64_t ref,uint64_t *size)
{
    *size=strlen((const char *)buf_job(ref)->src);return true;
}

int avio_put_str(AVIOContext *s,const char *str)
{
    BufferIO op={.s=s,.src=(const uint8_t *)str};uint64_t rc;
    return vive_avio_buf_put_string((uintptr_t)&op,str==NULL,&rc)?(int)rc:AVERROR_BUG;
}
static int64_t buf_print_read(AVIOContext *s,AVBPrint *print,int line,int64_t max)
{
    uint8_t scratch[1024];BufferIO op={.s=s,.print=print};uint64_t result;
    return vive_avio_buf_bprint((uintptr_t)&op,scratch,sizeof(scratch),line,max,&result)?(int64_t)result:AVERROR_BUG;
}
int64_t ff_read_line_to_bprint_overwrite(AVIOContext *s,AVBPrint *p){return buf_print_read(s,p,1,-1);}
int64_t ff_read_string_to_bprint_overwrite(AVIOContext *s,AVBPrint *p,int64_t max){return buf_print_read(s,p,0,max);}
int avio_read_to_bprint(AVIOContext *s,AVBPrint *p,size_t max)
{
    uint8_t scratch[1024];BufferIO op={.s=s,.print=p};uint64_t result;
    return vive_avio_buf_read_print((uintptr_t)&op,scratch,sizeof(scratch),max,&result)?(int)result:AVERROR_BUG;
}
int avio_vprintf(AVIOContext *s,const char *fmt,va_list ap)
{
    AVBPrint b;av_bprint_init(&b,0,INT_MAX);av_vbprintf(&b,fmt,ap);
    BufferIO op={.s=s,.print=&b};uint64_t rc;bool ok=vive_avio_buf_printf((uintptr_t)&op,&rc);
    av_bprint_finalize(&b,NULL);return ok?(int)rc:AVERROR_BUG;
}
int avio_printf(AVIOContext *s,const char *fmt,...)
{
    va_list args;va_start(args,fmt);int n=avio_vprintf(s,fmt,args);va_end(args);return n;
}
int ffio_copy_url_options(AVIOContext *s,AVDictionary **dict)
{
    BufferIO op={.s=s,.opts=dict};uint64_t rc;return vive_avio_buf_options((uintptr_t)&op,&rc)?(int)rc:AVERROR_BUG;
}
void avio_print_string_array(AVIOContext *s,const char *const strings[])
{
    BufferIO op={.s=s,.strings=strings};vive_avio_buf_strings((uintptr_t)&op);
}
int avio_pause(AVIOContext *s,int paused)
{
    BufferIO op={.s=s};uint64_t rc;return vive_avio_buf_pause((uintptr_t)&op,paused,&rc)?(int)rc:AVERROR_BUG;
}
int64_t avio_seek_time(AVIOContext *s,int stream,int64_t time,int flags)
{
    BufferIO op={.s=s};uint64_t rc;return vive_avio_buf_seek_time((uintptr_t)&op,stream,time,flags,&rc)?(int64_t)rc:AVERROR_BUG;
}
int ffio_read_size(AVIOContext *s,uint8_t *dst,int n)
{
    BufferIO op={.s=s,.dst=dst};uint64_t rc;return vive_avio_buf_checked_read((uintptr_t)&op,n,0,&rc)?(int)rc:AVERROR_BUG;
}
int ffio_read_indirect(AVIOContext *s,uint8_t *dst,int n,const uint8_t **data)
{
    *data=dst;BufferIO op={.s=s,.dst=dst,.borrow=data};uint64_t rc;return vive_avio_buf_checked_read((uintptr_t)&op,n,1,&rc)?(int)rc:AVERROR_BUG;
}
