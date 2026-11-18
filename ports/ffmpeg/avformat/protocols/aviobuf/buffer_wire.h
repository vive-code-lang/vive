/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_buf_put_byte(uint64_t ref,uint64_t value){avio_w8(buf_context(ref),value);return true;}
bool ff_vive_buf_span(uint64_t ref,const uint8_t *data,size_t n){avio_write(buf_context(ref),data,n);return true;}
bool ff_vive_buf_invalid_utf8(uint64_t ref,uint64_t big)
{
    av_log(buf_context(ref),AV_LOG_ERROR,"Invalid UTF8 sequence in avio_put_str16%s\n",big?"be":"le");return true;
}
static av_noinline uint64_t avio_integer_edge(AVIOContext *s,int bytes,int big,int writing,uint64_t value)
{
    BufferIO op = { .s = s, .byte = (uint8_t)value };
    uint64_t result;
    if (bytes == 1) {
        if (writing) {
            vive_url_buf_write((uintptr_t)&op,1,1);
            return 0;
        }
        return vive_io_next_byte((uintptr_t)&op,&result) ? result : 0;
    }
    return vive_avio_wire_integer((uintptr_t)&op,bytes,big,writing,value,&result) ? result : 0;
}
static av_always_inline uint64_t avio_integer(AVIOContext *s,int bytes,int big,int writing,uint64_t value)
{
    uint8_t *cursor = s->buf_ptr;
    ptrdiff_t available = s->buf_end - cursor;
    if (!writing && bytes <= available) {
        s->buf_ptr = cursor + bytes;
        struct vive_avio_buffered_word_result value = vive_avio_buffered_word(cursor,bytes,big);
        if (!value.ok) {
            s->buf_ptr = cursor;
            return 0;
        }
        return value.out_value;
    }
    if (writing && bytes < available) {
        if (vive_avio_buffer_word(cursor,bytes,big,value)) s->buf_ptr += bytes;
        return 0;
    }
    return avio_integer_edge(s,bytes,big,writing,value);
}
int avio_r8(AVIOContext *s){return avio_integer(s,1,0,0,0);}
void avio_w8(AVIOContext *s,int b){avio_integer(s,1,0,1,(uint8_t)b);}
#define AVIO_INTEGER(bits,type) \
    unsigned int avio_rl##bits(AVIOContext *s){return avio_integer(s,bits/8,0,0,0);} \
    unsigned int avio_rb##bits(AVIOContext *s){return avio_integer(s,bits/8,1,0,0);} \
    void avio_wl##bits(AVIOContext *s,type n){avio_integer(s,bits/8,0,1,n);} \
    void avio_wb##bits(AVIOContext *s,type n){avio_integer(s,bits/8,1,1,n);}
AVIO_INTEGER(16,unsigned int)
AVIO_INTEGER(24,unsigned int)
AVIO_INTEGER(32,unsigned int)
#undef AVIO_INTEGER
uint64_t avio_rl64(AVIOContext *s){return avio_integer(s,8,0,0,0);}
uint64_t avio_rb64(AVIOContext *s){return avio_integer(s,8,1,0,0);}
void avio_wl64(AVIOContext *s,uint64_t n){avio_integer(s,8,0,1,n);}
void avio_wb64(AVIOContext *s,uint64_t n){avio_integer(s,8,1,1,n);}
static int io_str16_out(AVIOContext *s,const char *v,int big)
{
    BufferIO op={.s=s};uint64_t rc;
    return vive_avio_wire_put16((uintptr_t)&op,(const uint8_t *)v,strlen(v)+1,big,&rc)?(int)rc:AVERROR_BUG;
}
int avio_put_str16le(AVIOContext *s,const char *v){return io_str16_out(s,v,0);}
int avio_put_str16be(AVIOContext *s,const char *v){return io_str16_out(s,v,1);}
static int io_str16_in(AVIOContext *s,int limit,char *out,int n,int big)
{
    BufferIO op={.s=s};uint64_t rc;
    return vive_avio_wire_get16((uintptr_t)&op,limit,big,(uint8_t *)out,FFMAX(n,0),&rc)?(int)rc:AVERROR_BUG;
}
int avio_get_str16le(AVIOContext *s,int limit,char *out,int n){return io_str16_in(s,limit,out,n,0);}
int avio_get_str16be(AVIOContext *s,int limit,char *out,int n){return io_str16_in(s,limit,out,n,1);}
int avio_get_str(AVIOContext *s,int limit,char *out,int n)
{
    BufferIO op={.s=s};uint64_t rc;
    return vive_avio_wire_get_string((uintptr_t)&op,limit,(uint8_t *)out,FFMAX(n,0),&rc)?(int)rc:AVERROR_BUG;
}
static int io_line(AVIOContext *s,char *out,int n,int chomp)
{
    BufferIO op={.s=s};uint64_t rc;
    return vive_avio_wire_line((uintptr_t)&op,(uint8_t *)out,n,chomp,&rc)?(int)rc:AVERROR_BUG;
}
int ff_get_line(AVIOContext *s,char *out,int n){return io_line(s,out,n,0);}
int ff_get_chomp_line(AVIOContext *s,char *out,int n){return io_line(s,out,n,1);}
static uint64_t io_varint(AVIOContext *s,int little,int write,unsigned n)
{
    BufferIO op={.s=s};uint64_t rc;
    return vive_avio_wire_varint((uintptr_t)&op,little,write,n,&rc)?rc:0;
}
uint64_t ffio_read_varlen(AVIOContext *s){return io_varint(s,0,0,0);}
unsigned int ffio_read_leb(AVIOContext *s){return io_varint(s,1,0,0);}
void ffio_write_leb(AVIOContext *s,unsigned n){io_varint(s,1,1,n);}
void ffio_write_lines(AVIOContext *s,const unsigned char *src,int n,const unsigned char *ending)
{
    BufferIO op={.s=s};
    if(n<0)n=strlen((const char *)src);
    if(!ending)ending=(const uint8_t *)"\n";
    vive_avio_wire_lines((uintptr_t)&op,src,n,ending,strlen((const char *)ending));
}
