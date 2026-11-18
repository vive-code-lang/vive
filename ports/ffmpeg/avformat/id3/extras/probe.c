/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/avassert.h"
#ifndef VIVE_PROBE_SOURCE
#define VIVE_PROBE_SOURCE "id3_extra_under_test.c"
#endif
#include VIVE_PROBE_SOURCE

static int errors, warnings, nodes[4], consumes[3], io_reads, io_seeks, geob_read_errors;
static void number(int64_t u) { fwrite(&u, sizeof(u), 1, stdout); }
static void bytes(const void *p, size_t n)
{
    number(n);
    if (n) av_assert0(p && fwrite(p, 1, n, stdout) == n);
}
static void string(const void *s) { number(!!s); if (s) bytes(s, strlen(s)); }
static void dictionary(const AVDictionary *d)
{
    const AVDictionaryEntry *entry = NULL;
    number(av_dict_count(d));
    while ((entry = av_dict_iterate(d, entry))) {
        string(entry->key); string(entry->value);
    }
}
static void log_message(void *ctx, int level, const char *fmt, va_list args)
{
    char msg[2048];
    int n = vsnprintf(msg, sizeof(msg), fmt, args);
    av_assert0(n >= 0 && n < sizeof(msg));
    if (level == AV_LOG_PANIC) fputs(msg,stderr);
    number('L'); number(level); bytes(msg,n);
    if (level <= AV_LOG_ERROR) errors++;
    else if (level <= AV_LOG_WARNING) warnings++;
}
typedef struct Input {
    const uint8_t *data;
    int size, pos, chunk, end_error;
} Input;
static int input_read(void *opaque, uint8_t *dest, int size)
{
    Input *in = opaque;
    int got = FFMIN(in->size-in->pos,FFMIN(in->chunk,size));
    io_reads++;
    number('R'); number(in->pos); number(size); number(got);
    if (!got) return in->end_error;
    memcpy(dest,in->data+in->pos,got);
    in->pos += got;
    return got;
}
static int64_t input_seek(void *opaque, int64_t at, int whence)
{
    Input *in = opaque;
    io_seeks++;
    number('S'); number(at); number(whence);
    if (whence == AVSEEK_SIZE) return in->size;
    if (whence != SEEK_SET || at < 0 || at > in->size) return AVERROR(EINVAL);
    return in->pos = at;
}
static void dump_list(ID3v2ExtraMeta *list, int count)
{
    for (ID3v2ExtraMeta *e = list; e; e=e->next) {
        number('E'); string(e->tag);
        if (!e->tag) continue;
        if (!strncmp(e->tag,"GEOB",4)) {
            ID3v2ExtraMetaGEOB *g = &e->data.geob;
            if (count) { nodes[0]++; geob_read_errors += g->datasize > INT_MAX; }
            number(g->datasize); string(g->mime_type); string(g->file_name); string(g->description);
            number(!!g->data);
            /* A negative AVIO read is stored as a uint32_t size upstream. */
            if (g->datasize <= INT_MAX) bytes(g->data, g->datasize);
        } else if (!strncmp(e->tag,"APIC",4)) {
            ID3v2ExtraMetaAPIC *p = &e->data.apic;
            if (count) nodes[1]++;
            number(p->id); string(p->type); string(p->description); number(!!p->buf);
            if (p->buf) bytes(p->buf->data, p->buf->size);
        } else if (!strncmp(e->tag,"CHAP",4)) {
            ID3v2ExtraMetaCHAP *c = &e->data.chap;
            if (count) nodes[2]++;
            string(c->element_id); number(c->start); number(c->end); dictionary(c->meta);
        } else if (!strncmp(e->tag,"PRIV",4)) {
            ID3v2ExtraMetaPRIV *p = &e->data.priv;
            if (count) nodes[3]++;
            string(p->owner); bytes(p->data,p->datasize);
        }
    }
    number(0);
}
static void dump_format(AVFormatContext *s)
{
    dictionary(s->metadata); number(s->nb_streams);
    for (unsigned i=0; i<s->nb_streams; i++) {
        AVStream *st=s->streams[i]; AVPacket *p=&st->attached_pic;
        number(st->index); number(st->codecpar->codec_id); number(st->codecpar->codec_type);
        number(st->disposition); dictionary(st->metadata);
        number(p->flags); number(p->stream_index); number(p->pts); number(p->dts);
        number(!!p->buf); bytes(p->data,p->size);
    }
    number(s->nb_chapters);
    for (unsigned i=0; i<s->nb_chapters; i++) {
        AVChapter *c=s->chapters[i];
        number(c->id); number(c->start); number(c->end);
        number(c->time_base.num); number(c->time_base.den); dictionary(c->metadata);
    }
}
static void one(const uint32_t *row, const uint8_t *buf)
{
    unsigned mode=row[0], wide=row[2], size=row[4], flags=row[9];
    char tag[5]={0};
    AV_WB32(tag,row[1]);
    Input input={buf,size,0,row[5],flags&4 ? AVERROR(EIO) : AVERROR_EOF};
    AVIOContext *pb=avio_alloc_context(av_malloc(32),32,0,&input,input_read,NULL,row[6] ? input_seek : NULL);
    AVFormatContext *s=avformat_alloc_context();
    AVDictionary *meta=NULL;
    ID3v2ExtraMeta *head=NULL;
    av_assert0(s && pb);
    s->pb=pb;
    if (flags&1) {
        av_dict_set(&meta,"id3v2_priv.owner","dictionary",0);
        av_dict_set(&s->metadata,"id3v2_priv.owner","format",0);
        avformat_new_stream(s,NULL);
        avpriv_new_chapter(s,0,(AVRational){1,11},1,2,"existing");
    }
    if (row[7]) av_max_alloc(row[7]);
    if (mode == 0) {
        ExtraMetaList list={0};
        const ID3v2EMFunc *func=get_extra_meta_func(tag,wide);
        number(!!func);
        if (func) func->read(s,pb,(int32_t)row[3],tag,&list,wide);
        head=list.head;
        number(list.tail == list.head);
        if (list.tail) string(list.tail->tag);
    } else if (mode == 1) {
        ff_id3v2_read(s,"ID3",&head,0);
    } else {
        ff_id3v2_read_dict(pb,&meta,"ID3",&head);
    }
    av_max_alloc(INT_MAX);
    number(avio_tell(pb)); number(pb->eof_reached); number(pb->error); number(input.pos);
    if ((flags&2) && head) {
        if (!strcmp(head->tag,"GEOB")) head->tag="GEOB.more";
        if (!strcmp(head->tag,"APIC")) head->tag="APIC.more";
        if (!strcmp(head->tag,"CHAP")) head->tag="CHAP.more";
        if (!strcmp(head->tag,"PRIV")) head->tag="PRIV.more";
    }
    dump_list(head,1);
    if (row[8]) av_max_alloc(row[8]);
    int r=ff_id3v2_parse_apic(s,head); number(r); consumes[0] += r<0;
    r=ff_id3v2_parse_chapters(s,head); number(r); consumes[1] += r<0;
    r=ff_id3v2_parse_priv_dict(&meta,head); number(r); consumes[2] += r<0;
    number(ff_id3v2_parse_priv(s,head));
    av_max_alloc(INT_MAX);
    dictionary(meta); dump_format(s); dump_list(head,0);
    ff_id3v2_free_extra_meta(&head); av_assert0(!head);
    av_dict_free(&meta); avformat_free_context(s); av_freep(&pb->buffer); avio_context_free(&pb);
}
typedef struct PictureOwner {
    ID3v2ExtraMeta *node, *redirect;
    int released;
} PictureOwner;

static void release_picture(void *opaque, uint8_t *buf)
{
    PictureOwner *owner = opaque;
    owner->released++;
    if (owner->redirect) owner->node->next = owner->redirect;
    av_free(buf);
}

static ID3v2ExtraMeta *owned_picture(PictureOwner *owner)
{
    ID3v2ExtraMeta *p = av_mallocz(sizeof(*p));
    uint8_t *buf = av_mallocz(1 + AV_INPUT_BUFFER_PADDING_SIZE);
    av_assert0(p && buf);
    p->tag = "APIC";
    p->data.apic.buf = av_buffer_create(buf,1+AV_INPUT_BUFFER_PADDING_SIZE,release_picture,owner,0);
    p->data.apic.description = (uint8_t *)av_strdup("owned");
    p->data.apic.type = "Cover (front)";
    p->data.apic.id = AV_CODEC_ID_MJPEG;
    owner->node = p;
    return p;
}

static void ownership(void)
{
    PictureOwner owners[4] = {0};
    ID3v2ExtraMeta *first = owned_picture(&owners[0]);
    ID3v2ExtraMeta *second = owned_picture(&owners[1]);
    first->next = second;
    owners[0].redirect = owned_picture(&owners[2]);
    ff_id3v2_free_extra_meta(&first);
    av_assert0(!first && owners[0].released == 1 && !owners[1].released && owners[2].released == 1);
    ff_id3v2_free_extra_meta(&second);
    av_assert0(owners[1].released == 1);
    first = owned_picture(&owners[3]);
    AVFormatContext *s = avformat_alloc_context();
    av_assert0(s && !ff_id3v2_parse_apic(s,first) && !first->data.apic.buf);
    ff_id3v2_free_extra_meta(&first);
    av_assert0(!owners[3].released);
    avformat_free_context(s);
    av_assert0(owners[3].released == 1);
}
int main(int argc, char **argv)
{
    av_assert0(argc==3);
    FILE *in=fopen(argv[1],"rb"), *index=fopen(argv[2],"w");
    av_assert0(in && index);
    av_log_set_callback(log_message);
    av_log_set_level(AV_LOG_DEBUG);
    ownership();
    unsigned cases=0;
    uint8_t packed[40];
    while (fread(packed,1,sizeof(packed),in)==sizeof(packed)) {
        uint32_t row[10];
        for (int i=0;i<10;i++) row[i]=AV_RB32(packed+4*i);
        uint8_t *buf=av_mallocz(row[4]+AV_INPUT_BUFFER_PADDING_SIZE);
        av_assert0(buf && fread(buf,1,row[4],in)==row[4]);
        one(row,buf);
        fprintf(index,"%lld\n",(long long)ftell(stdout));
        av_free(buf); cases++;
    }
    av_assert0(feof(in));
    fclose(in); fclose(index);
    fprintf(stderr,"cases=%u geob=%d apic=%d chap=%d priv=%d errors=%d warnings=%d "
                   "picture_failures=%d chapter_copy_failures=%d private_failures=%d reads=%d seeks=%d geob_read_errors=%d\n",
            cases,nodes[0],nodes[1],nodes[2],nodes[3],errors,warnings,
            consumes[0],consumes[1],consumes[2],io_reads,io_seeks,geob_read_errors);
    return ferror(stdout) != 0;
}
