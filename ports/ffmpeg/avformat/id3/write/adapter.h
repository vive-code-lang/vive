/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_id3_writer.h"
#include "libavutil/avassert.h"

typedef struct Id3Writer {
    AVFormatContext *s;
    ID3v2EncContext *id3;
    AVDictionary **dict;
    const AVDictionaryEntry *entry;
    AVPacket *picture;
    AVStream *stream;
    AVIOContext *current;
} Id3Writer;

static Id3Writer *idw(uint64_t p) { return (Id3Writer *)(uintptr_t)p; }
static AVIOContext *io(uint64_t p) { return (AVIOContext *)(uintptr_t)p; }
static const char *text(uint64_t p) { return (const char *)(uintptr_t)p; }

bool ff_vive_idw_number(uint64_t out,uint64_t width,uint64_t v)
{
    if(width==1) avio_w8(io(out),v);
    else if(width==2) avio_wb16(io(out),v);
    else avio_wb32(io(out),v);
    return true;
}
bool ff_vive_idw_put(uint64_t out,const uint8_t *src,size_t n)
{ avio_write(io(out),src,n);return true; }
bool ff_vive_idw_string(uint64_t out,uint64_t value,uint64_t wide,uint64_t *n)
{ *n=wide?avio_put_str16le(io(out),text(value)):avio_put_str(io(out),text(value));return true; }
bool ff_vive_idw_tell(uint64_t out,uint64_t *p)
{ *p=avio_tell(io(out));return true; }
bool ff_vive_idw_seek(uint64_t out,uint64_t pos)
{ avio_seek(io(out),(int64_t)pos,SEEK_SET);return true; }
bool ff_vive_idw_fill(uint64_t out,uint64_t count)
{ ffio_fill(io(out),0,(int)count);return true; }

bool ff_vive_idw_buffer(uint64_t *rc,uint64_t *out)
{
    AVIOContext *p=NULL;*rc=avio_open_dyn_buf(&p);*out=(uintptr_t)p;return true;
}
bool ff_vive_idw_size(uint64_t out,uint64_t *n)
{ uint8_t *data;*n=avio_get_dyn_buf(io(out),&data);return true; }
bool ff_vive_idw_copy(uint64_t dst,uint64_t src)
{ uint8_t *data;int n=avio_get_dyn_buf(io(src),&data);avio_write(io(dst),data,n);return true; }
bool ff_vive_idw_release(uint64_t out)
{ AVIOContext *p=io(out);ffio_free_dyn_buf(&p);return true; }
bool ff_vive_idw_high(uint64_t value,uint64_t *yes)
{
    const unsigned char *p=(const unsigned char *)text(value);
    while(*p && *p<128)++p;
    *yes=*p!=0;return true;
}
bool ff_vive_idw_value(uint64_t job,uint64_t field,uint64_t *value)
{ const AVDictionaryEntry *e=idw(job)->entry;*value=(uintptr_t)(field?e->value:e->key);return true; }
bool ff_vive_idw_table(uint64_t family,uint64_t row,uint64_t *id)
{
    const char (*table)[4]=family==0?ff_id3v2_tags:family==1?ff_id3v2_3_tags:ff_id3v2_4_tags;
    *id=table[row][0]?AV_RB32(table[row]):0;return true;
}
bool ff_vive_idw_escape(uint64_t job,uint64_t index)
{
    Id3Writer *w=idw(job);
    av_log(w->current,AV_LOG_ERROR,"Invalid escape '\\x%.2s' in metadata tag '" ID3v2_PRIV_METADATA_PREFIX "%s'.\n",
           w->entry->value+index,w->entry->key+strlen(ID3v2_PRIV_METADATA_PREFIX));
    return true;
}
bool ff_vive_idw_next(uint64_t job,uint64_t *found)
{ Id3Writer *w=idw(job);w->entry=av_dict_iterate(*w->dict,w->entry);*found=!!w->entry;return true; }
bool ff_vive_idw_reset(uint64_t job)
{ idw(job)->entry=NULL;return true; }
bool ff_vive_idw_convert(uint64_t job,uint64_t kind)
{ ff_metadata_conv(idw(job)->dict,kind?ff_id3v2_4_metadata_conv:ff_id3v2_34_metadata_conv,NULL);return true; }
bool ff_vive_idw_split(uint64_t job)
{
    AVDictionary **p=idw(job)->dict,*dst=NULL;
    const AVDictionaryEntry *e=NULL;
    while((e=av_dict_iterate(*p,e))) {
        if(!av_strcasecmp(e->key,"date")) {
            uint64_t split,n,packed;char year[5]={0},date[5]={0};
            av_assert0(vive_id3_write_date((const uint8_t *)e->value,strlen(e->value),&split,&n,&packed));
            if(split) {
                memcpy(year,e->value,n);av_dict_set(&dst,"TYER",year,0);
                if(packed){AV_WB32(date,packed);av_dict_set(&dst,"TDAT",date,0);}
                continue;
            }
        }
        av_dict_set(&dst,e->key,e->value,0);
    }
    av_dict_free(p);*p=dst;return true;
}
bool ff_vive_idw_entry(uint64_t raw,uint64_t out,uint64_t version,uint64_t enc,uint64_t *n)
{
    Id3Writer *w=idw(raw);
    w->current=io(out);
    return vive_id3_write_entry(raw,out,version,enc,(const uint8_t *)w->entry->key,strlen(w->entry->key),
                                (const uint8_t *)w->entry->value,strlen(w->entry->value),n);
}
bool ff_vive_idw_length(uint64_t job,uint64_t n)
{ idw(job)->id3->len+=(int)n;return true; }
bool ff_vive_idw_standardize(uint64_t job)
{ ff_standardize_creation_time(idw(job)->s);return true; }
bool ff_vive_idw_dictionary(uint64_t job,uint64_t chapter)
{ Id3Writer *w=idw(job);w->dict=chapter==UINT64_MAX?&w->s->metadata:&w->s->chapters[chapter]->metadata;return true; }
bool ff_vive_idw_name(uint64_t out,uint64_t i,uint64_t *n)
{
    char name[32];snprintf(name,sizeof(name),"ch%u",(unsigned)i);*n=avio_put_str(io(out),name);return true;
}
bool ff_vive_idw_time(uint64_t job,uint64_t i,uint64_t *start,uint64_t *end)
{
    AVChapter *ch=idw(job)->s->chapters[i];
    AVRational milliseconds={1,1000};
    *start=(uint32_t)av_rescale_q(ch->start,ch->time_base,milliseconds);
    *end=(uint32_t)av_rescale_q(ch->end,ch->time_base,milliseconds);return true;
}
bool ff_vive_idw_mime(uint64_t job,uint64_t row,uint64_t *found,uint64_t *value)
{
    const CodecMime *m=&ff_id3v2_mime_tags[row];
    *found=m->id!=AV_CODEC_ID_NONE;
    *value=(uintptr_t)(m->id==idw(job)->stream->codecpar->codec_id?m->str:NULL);return true;
}
bool ff_vive_idw_type(uint64_t job,uint64_t row,uint64_t *match)
{
    const AVDictionaryEntry *e=av_dict_get(idw(job)->stream->metadata,"comment",NULL,0);
    *match=e&&!av_strcasecmp(e->value,ff_id3v2_picture_types[row]);return true;
}
bool ff_vive_idw_title(uint64_t job,uint64_t *value)
{
    const AVDictionaryEntry *e=av_dict_get(idw(job)->stream->metadata,"title",NULL,0);
    *value=(uintptr_t)(e?e->value:"");return true;
}
bool ff_vive_idw_image(uint64_t job,uint64_t out)
{ AVPacket *pkt=idw(job)->picture;avio_write(io(out),pkt->data,pkt->size);return true; }
bool ff_vive_idw_unknown(uint64_t job)
{
    Id3Writer *w=idw(job);av_log(w->s,AV_LOG_ERROR,"No mimetype is known for stream %d, cannot write an attached picture.\n",w->stream->index);return true;
}

void ff_id3v2_start(ID3v2EncContext *id3,AVIOContext *pb,int version,const char *magic)
{
    uint64_t pos;id3->version=version;
    av_assert0(vive_id3_write_start((uintptr_t)pb,AV_RB24(magic),version,&pos));id3->size_pos=pos;
}
int ff_id3v2_write_metadata(AVFormatContext *s,ID3v2EncContext *id3)
{
    Id3Writer job={.s=s,.id3=id3};uint64_t rc;
    return vive_id3_write_metadata((uintptr_t)&job,(uintptr_t)s->pb,id3->version,s->nb_chapters,&rc)?(int)rc:AVERROR_EXTERNAL;
}
int ff_id3v2_write_apic(AVFormatContext *s,ID3v2EncContext *id3,AVPacket *pkt)
{
    Id3Writer job={.s=s,.id3=id3,.picture=pkt,.stream=s->streams[pkt->stream_index]};uint64_t rc;
    return vive_id3_write_picture((uintptr_t)&job,(uintptr_t)s->pb,id3->version,&rc)?(int)rc:AVERROR_EXTERNAL;
}
void ff_id3v2_finish(ID3v2EncContext *id3,AVIOContext *pb,int padding)
{
    uint64_t len;av_assert0(vive_id3_write_finish((uintptr_t)pb,id3->size_pos,id3->len,(uint32_t)padding,&len));id3->len=len;
}
int ff_id3v2_write_simple(AVFormatContext *s,int version,const char *magic)
{
    ID3v2EncContext id={0};ff_id3v2_start(&id,s->pb,version,magic);
    int rc=ff_id3v2_write_metadata(s,&id);if(rc<0)return rc;
    ff_id3v2_finish(&id,s->pb,s->metadata_header_padding);return 0;
}
