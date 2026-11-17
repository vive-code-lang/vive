/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included by id3v2.c after decode_str, read_ttag and list_append. */
#include "vive_id3_extra.h"
#include <limits.h>

typedef struct ID3ExtraRead {
    AVFormatContext *s;
    AVIOContext *pb;
    const char *tag;
    ExtraMetaList *list;
    ID3v2ExtraMeta *node;
    char mime[64], subtag[5];
} ID3ExtraRead;

typedef struct ID3PicturePublish {
    AVFormatContext *s;
    AVStream *stream;
} ID3PicturePublish;

typedef struct ID3PrivatePublish {
    AVDictionary **metadata;
    AVBPrint text;
    char *key, *value;
} ID3PrivatePublish;

static ID3ExtraRead *id3ex_read(uint64_t job) { return (ID3ExtraRead *)(uintptr_t)job; }
static ID3PicturePublish *id3ex_pic(uint64_t job) { return (ID3PicturePublish *)(uintptr_t)job; }
static ID3PrivatePublish *id3ex_priv(uint64_t job) { return (ID3PrivatePublish *)(uintptr_t)job; }

static unsigned id3ex_kind(const char *tag, int wide, int *exact)
{
    uint64_t kind;
    size_t n = tag ? av_strnlen(tag, exact ? 5 : wide ? 4 : 3) : 0;
    if (exact)
        *exact = n == 4;
    vive_id3_extra_kind((const uint8_t *)tag, n, wide, &kind);
    return kind;
}

bool ff_vive_id3ex_release(uint64_t payload, uint64_t kind, uint64_t field)
{
    void *obj = (void *)(uintptr_t)payload;
    switch (kind) {
    case 0: {
        ID3v2ExtraMetaGEOB *g = obj;
        uint8_t **slots[] = { &g->mime_type, &g->file_name, &g->description, &g->data };
        av_freep(slots[field]);
        break;
    }
    case 1: {
        ID3v2ExtraMetaAPIC *p = obj;
        if (field) av_freep(&p->description);
        else av_buffer_unref(&p->buf);
        break;
    }
    case 2: {
        ID3v2ExtraMetaCHAP *c = obj;
        if (field) av_dict_free(&c->meta);
        else av_freep(&c->element_id);
        break;
    }
    case 3: {
        ID3v2ExtraMetaPRIV *p = obj;
        av_freep(field ? &p->data : &p->owner);
        break;
    }
    }
    return true;
}

bool ff_vive_id3ex_new(uint64_t job, uint64_t *payload)
{
    ID3ExtraRead *j = id3ex_read(job);
    j->node = av_mallocz(sizeof(*j->node));
    *payload = j->node ? (uintptr_t)&j->node->data : 0;
    return true;
}

bool ff_vive_id3ex_discard(uint64_t job, uint64_t plain)
{
    ID3ExtraRead *j = id3ex_read(job);
    if (plain) av_free(j->node);
    else av_freep(&j->node);
    return true;
}

bool ff_vive_id3ex_append(uint64_t job, uint64_t kind)
{
    static const char *const tags[] = { "GEOB", "APIC", "CHAP", "PRIV" };
    ID3ExtraRead *j = id3ex_read(job);
    j->node->tag = tags[kind];
    list_append(j->node, j->list);
    return true;
}

bool ff_vive_id3ex_r8(uint64_t job, uint64_t *value)
{
    *value = avio_r8(id3ex_read(job)->pb);
    return true;
}

bool ff_vive_id3ex_rb32(uint64_t job, uint64_t *value)
{
    *value = avio_rb32(id3ex_read(job)->pb);
    return true;
}

bool ff_vive_id3ex_tell(uint64_t job, uint64_t *value)
{
    *value = avio_tell(id3ex_read(job)->pb);
    return true;
}

bool ff_vive_id3ex_seek(uint64_t job, uint64_t pos)
{
    avio_seek(id3ex_read(job)->pb, (int64_t)pos, SEEK_SET);
    return true;
}

bool ff_vive_id3ex_skip(uint64_t job, uint64_t len)
{
    avio_skip(id3ex_read(job)->pb, len);
    return true;
}

bool ff_vive_id3ex_decode(uint64_t job, uint64_t field, uint64_t encoding, uint64_t count,
                          uint64_t *status, uint64_t *remaining)
{
    ID3ExtraRead *j = id3ex_read(job);
    ID3v2ExtraMeta *node = j->node;
    uint8_t **slots[] = { &node->data.geob.mime_type, &node->data.geob.file_name,
                          &node->data.geob.description, &node->data.apic.description,
                          &node->data.chap.element_id, &node->data.priv.owner };
    int left = (int)count;
    *status = (int64_t)decode_str(j->s, j->pb, (int)encoding, slots[field], &left);
    *remaining = (int64_t)left;
    return true;
}

bool ff_vive_id3ex_alloc_blob(uint64_t job, uint64_t kind, uint64_t count, uint64_t *ok)
{
    ID3v2ExtraMeta *node = id3ex_read(job)->node;
    if (kind == 1) {
        node->data.apic.buf = av_buffer_alloc((int)count + AV_INPUT_BUFFER_PADDING_SIZE);
        *ok = !!node->data.apic.buf;
    } else {
        uint8_t **slot = kind == 0 ? &node->data.geob.data : &node->data.priv.data;
        *slot = av_malloc((int)count);
        *ok = !!*slot;
    }
    return true;
}

bool ff_vive_id3ex_read_blob(uint64_t job, uint64_t kind, uint64_t count, uint64_t *actual)
{
    ID3ExtraRead *j = id3ex_read(job);
    ID3v2ExtraMeta *node = j->node;
    uint8_t *target = kind == 0 ? node->data.geob.data
                    : kind == 1 ? node->data.apic.buf->data : node->data.priv.data;
    *actual = (int64_t)avio_read(j->pb, target, (int)count);
    return true;
}

bool ff_vive_id3ex_size(uint64_t job, uint64_t kind, uint64_t size)
{
    ID3v2ExtraMeta *node = id3ex_read(job)->node;
    if (kind == 0) node->data.geob.datasize = size;
    else node->data.priv.datasize = size;
    return true;
}

bool ff_vive_id3ex_mime_string(uint64_t job, uint64_t len, uint64_t *read)
{
    ID3ExtraRead *j = id3ex_read(job);
    *read = (int64_t)avio_get_str(j->pb, (int)len, j->mime, sizeof(j->mime));
    return true;
}

bool ff_vive_id3ex_mime_legacy(uint64_t job, uint64_t *read)
{
    ID3ExtraRead *j = id3ex_read(job);
    *read = (int64_t)avio_read(j->pb, (uint8_t *)j->mime, 3);
    j->mime[3] = 0;
    return true;
}

bool ff_vive_id3ex_set_mime(uint64_t job, uint64_t *known)
{
    ID3ExtraRead *j = id3ex_read(job);
    uint64_t index;
    if (!vive_id3_extra_mime((const uint8_t *)j->mime, strlen(j->mime), &index))
        return false;
    enum AVCodecID id = ff_id3v2_mime_tags[index].id;
    *known = id != AV_CODEC_ID_NONE;
    if (*known) j->node->data.apic.id = id;
    return true;
}

bool ff_vive_id3ex_type(uint64_t job, uint64_t index)
{
    id3ex_read(job)->node->data.apic.type = ff_id3v2_picture_types[index];
    return true;
}

bool ff_vive_id3ex_finish_picture(uint64_t job, uint64_t size)
{
    ID3v2ExtraMeta *node = id3ex_read(job)->node;
    ID3v2ExtraMetaAPIC *p = &node->data.apic;
    memset(p->buf->data + size, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    node->tag = "APIC";
    return vive_id3_extra_trim(p->description, strlen((const char *)p->description));
}

bool ff_vive_id3ex_times(uint64_t job, uint64_t start, uint64_t end)
{
    ID3v2ExtraMetaCHAP *c = &id3ex_read(job)->node->data.chap;
    c->start = start;
    c->end = end;
    return true;
}

bool ff_vive_id3ex_subtag(uint64_t job, uint64_t *actual, uint64_t *text)
{
    ID3ExtraRead *j = id3ex_read(job);
    *actual = (int64_t)avio_read(j->pb, (uint8_t *)j->subtag, 4);
    j->subtag[4] = 0;
    *text = j->subtag[0] == 'T';
    return true;
}

bool ff_vive_id3ex_text(uint64_t job, uint64_t len)
{
    ID3ExtraRead *j = id3ex_read(job);
    read_ttag(j->s, j->pb, (int)len, &j->node->data.chap.meta, j->subtag);
    return true;
}

bool ff_vive_id3ex_convert(uint64_t job)
{
    AVDictionary **meta = &id3ex_read(job)->node->data.chap.meta;
    ff_metadata_conv(meta, NULL, ff_id3v2_34_metadata_conv);
    ff_metadata_conv(meta, NULL, ff_id3v2_4_metadata_conv);
    return true;
}

bool ff_vive_id3ex_log(uint64_t job, uint64_t reason, uint64_t value)
{
    ID3ExtraRead *j = id3ex_read(job);
    switch (reason) {
    case 0: av_log(j->s, AV_LOG_ERROR, "Failed to alloc %zu bytes\n", sizeof(*j->node)); break;
    case 1: av_log(j->s, AV_LOG_ERROR, "Failed to alloc %d bytes\n", (int)value); break;
    case 2: av_log(j->s, AV_LOG_WARNING, "Error reading GEOB frame, data truncated.\n"); break;
    case 3: av_log(j->s, AV_LOG_ERROR, "Error reading frame %s, skipped\n", j->tag); break;
    case 4: av_log(j->s, AV_LOG_WARNING, "Unknown attached picture mimetype: %s, skipping.\n", j->mime); break;
    case 5: av_log(j->s, AV_LOG_WARNING, "Unknown attached picture type %d.\n", (int)value); break;
    case 6: av_log(j->s, AV_LOG_ERROR, "Error decoding attached picture description.\n"); break;
    }
    return true;
}

bool ff_vive_id3ex_node(uint64_t obj, uint64_t action, uint64_t *kind,
                        uint64_t *exact, uint64_t *payload)
{
    ID3v2ExtraMeta *node = (ID3v2ExtraMeta *)(uintptr_t)obj;
    int full = 0;
    *kind = id3ex_kind(node->tag, 1, action ? &full : NULL);
    *exact = full;
    *payload = (uintptr_t)&node->data;
    return true;
}

bool ff_vive_id3ex_next(uint64_t obj, uint64_t *next)
{
    *next = (uintptr_t)((ID3v2ExtraMeta *)(uintptr_t)obj)->next;
    return true;
}

bool ff_vive_id3ex_free_node(uint64_t obj)
{
    ID3v2ExtraMeta *node = (ID3v2ExtraMeta *)(uintptr_t)obj;
    av_freep(&node);
    return true;
}

bool ff_vive_id3ex_attach(uint64_t job, uint64_t obj, uint64_t *rc)
{
    ID3PicturePublish *j = id3ex_pic(job);
    ID3v2ExtraMetaAPIC *apic = (ID3v2ExtraMetaAPIC *)(uintptr_t)obj;
    int ret = ff_add_attached_pic(j->s, NULL, NULL, &apic->buf, 0);
    *rc = (int64_t)ret;
    if (ret >= 0) j->stream = j->s->streams[j->s->nb_streams - 1];
    return true;
}

bool ff_vive_id3ex_picture_info(uint64_t job, uint64_t obj, uint64_t *signature, uint64_t *title)
{
    ID3v2ExtraMetaAPIC *apic = (ID3v2ExtraMetaAPIC *)(uintptr_t)obj;
    AVStream *st = id3ex_pic(job)->stream;
    *signature = AV_RB64(st->attached_pic.data);
    *title = !!apic->description[0];
    return true;
}

bool ff_vive_id3ex_picture_codec(uint64_t job, uint64_t obj, uint64_t png)
{
    ID3v2ExtraMetaAPIC *apic = (ID3v2ExtraMetaAPIC *)(uintptr_t)obj;
    id3ex_pic(job)->stream->codecpar->codec_id = png ? AV_CODEC_ID_PNG : apic->id;
    return true;
}

bool ff_vive_id3ex_picture_metadata(uint64_t job, uint64_t obj, uint64_t title)
{
    ID3v2ExtraMetaAPIC *apic = (ID3v2ExtraMetaAPIC *)(uintptr_t)obj;
    AVDictionary **metadata = &id3ex_pic(job)->stream->metadata;
    if (title) av_dict_set(metadata, "title", (const char *)apic->description, 0);
    else av_dict_set(metadata, "comment", apic->type, 0);
    return true;
}

bool ff_vive_id3ex_new_chapter(uint64_t job, uint64_t obj, uint64_t id, uint64_t *chapter)
{
    ID3v2ExtraMetaCHAP *c = (ID3v2ExtraMetaCHAP *)(uintptr_t)obj;
    *chapter = (uintptr_t)avpriv_new_chapter((AVFormatContext *)(uintptr_t)job, id, (AVRational){1, 1000},
                                            c->start, c->end, (const char *)c->element_id);
    return true;
}

bool ff_vive_id3ex_copy_chapter(uint64_t obj, uint64_t chapter, uint64_t *rc)
{
    ID3v2ExtraMetaCHAP *c = (ID3v2ExtraMetaCHAP *)(uintptr_t)obj;
    AVChapter *dst = (AVChapter *)(uintptr_t)chapter;
    *rc = (int64_t)av_dict_copy(&dst->metadata, c->meta, 0);
    return true;
}

bool ff_vive_id3ex_priv_begin(uint64_t job, uint64_t obj, uint64_t *rc)
{
    ID3PrivatePublish *j = id3ex_priv(job);
    ID3v2ExtraMetaPRIV *p = (ID3v2ExtraMetaPRIV *)(uintptr_t)obj;
    j->key = av_asprintf(ID3v2_PRIV_METADATA_PREFIX "%s", p->owner);
    *rc = j->key ? 0 : (int64_t)AVERROR(ENOMEM);
    if (j->key) av_bprint_init(&j->text, p->datasize + 1, AV_BPRINT_SIZE_UNLIMITED);
    return true;
}

bool ff_vive_id3ex_priv_render(uint64_t job, uint64_t obj)
{
    ID3v2ExtraMetaPRIV *p = (ID3v2ExtraMetaPRIV *)(uintptr_t)obj;
    return vive_id3_extra_escape(p->data, p->datasize, job);
}

bool ff_vive_id3ex_priv_put(uint64_t job, uint64_t word, uint64_t count)
{
    uint8_t bytes[4];
    AV_WB32(bytes, word);
    av_bprint_append_data(&id3ex_priv(job)->text, (const char *)bytes + 4 - count, count);
    return true;
}

bool ff_vive_id3ex_priv_end(uint64_t job, uint64_t *rc)
{
    ID3PrivatePublish *j = id3ex_priv(job);
    *rc = (int64_t)av_bprint_finalize(&j->text, &j->value);
    return true;
}

bool ff_vive_id3ex_free_key(uint64_t job)
{
    av_free(id3ex_priv(job)->key);
    return true;
}

bool ff_vive_id3ex_priv_set(uint64_t job, uint64_t *rc)
{
    ID3PrivatePublish *j = id3ex_priv(job);
    *rc = (int64_t)av_dict_set(j->metadata, j->key, j->value,
                              AV_DICT_DONT_OVERWRITE | AV_DICT_DONT_STRDUP_KEY | AV_DICT_DONT_STRDUP_VAL);
    return true;
}

#define ID3_EXTRA_READER(read_name, free_name, kind)                                   \
static void read_name(AVFormatContext *s, AVIOContext *pb, int len, const char *tag,  \
                      ExtraMetaList *list, int wide)                                 \
{                                                                                    \
    ID3ExtraRead job = { .s = s, .pb = pb, .tag = tag, .list = list };               \
    vive_id3_extra_read((uintptr_t)&job, kind, (int64_t)len, wide, CHAR_MIN < 0,      \
                        FF_ARRAY_ELEMS(ff_id3v2_picture_types));                     \
}                                                                                    \
static void free_name(void *obj) { vive_id3_extra_release((uintptr_t)obj, kind); }

ID3_EXTRA_READER(read_geobtag, free_geobtag, 0)
ID3_EXTRA_READER(read_apic, free_apic, 1)
ID3_EXTRA_READER(read_chapter, free_chapter, 2)
ID3_EXTRA_READER(read_priv, free_priv, 3)
#undef ID3_EXTRA_READER

void ff_id3v2_free_extra_meta(ID3v2ExtraMeta **extra)
{
    uint64_t ignored;
    vive_id3_extra_walk(0, (uintptr_t)*extra, 0, &ignored);
    *extra = NULL;
}

static int id3ex_publish(void *job, ID3v2ExtraMeta *first, unsigned action)
{
    uint64_t rc;
    return vive_id3_extra_walk((uintptr_t)job, (uintptr_t)first, action, &rc) ? (int)rc : AVERROR_EXTERNAL;
}

int ff_id3v2_parse_apic(AVFormatContext *s, ID3v2ExtraMeta *extra)
{
    ID3PicturePublish job = { .s = s };
    return id3ex_publish(&job, extra, 1);
}

int ff_id3v2_parse_chapters(AVFormatContext *s, ID3v2ExtraMeta *extra)
{
    return id3ex_publish(s, extra, 2);
}

int ff_id3v2_parse_priv_dict(AVDictionary **metadata, ID3v2ExtraMeta *extra)
{
    ID3PrivatePublish job;
    job.metadata = metadata;
    return id3ex_publish(&job, extra, 3);
}

int ff_id3v2_parse_priv(AVFormatContext *s, ID3v2ExtraMeta *extra)
{
    return ff_id3v2_parse_priv_dict(&s->metadata, extra);
}
