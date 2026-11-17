/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_tags.h"

typedef struct MkvTagWriter {
    AVFormatContext *ctx;
    MatroskaTag *tags;
    AVDictionary **metadata;
    char *prefix;
    char key[1024];
    size_t used;
} MkvTagWriter;

static MkvTagWriter *mkv_tag_writer(uint64_t h) { return (MkvTagWriter *)(uintptr_t)h; }
static MatroskaDemuxContext *mkv_tag_demux(uint64_t h) { return (MatroskaDemuxContext *)(uintptr_t)h; }

bool ff_vive_mkv_tag_item(uint64_t host, uint64_t i, uint64_t *row, uint64_t *name,
                          uint64_t *value, uint64_t *lang, uint64_t *def, uint64_t *children)
{
    MatroskaTag *t = &mkv_tag_writer(host)->tags[i];
    *row = (uintptr_t)t;
    *name = (uintptr_t)t->name;
    *value = (uintptr_t)t->string;
    *lang = (uintptr_t)t->lang;
    *def = t->def;
    *children = t->sub.nb_elem;
    return true;
}

bool ff_vive_mkv_tag_language(uint64_t language, uint64_t *present)
{
    const uint8_t *lang = (const uint8_t *)(uintptr_t)language;
    return vive_mkv_tags_language(lang, strlen((const char *)lang), present);
}

bool ff_vive_mkv_tag_format(uint64_t host, uint64_t name)
{
    MkvTagWriter *w = mkv_tag_writer(host);
    uint64_t used;
    if (!vive_mkv_tags_key((uint8_t *)w->key, sizeof(w->key), (const uint8_t *)w->prefix,
                           w->prefix ? strlen(w->prefix) : 0, (const uint8_t *)(uintptr_t)name,
                           strlen((const char *)(uintptr_t)name), !!w->prefix, &used))
        return false;
    w->used = used;
    return true;
}

bool ff_vive_mkv_tag_suffix(uint64_t host, uint64_t lang)
{
    MkvTagWriter *w = mkv_tag_writer(host);
    uint64_t used;
    if (!vive_mkv_tags_suffix((uint8_t *)w->key, sizeof(w->key), (const uint8_t *)(uintptr_t)lang,
                              strlen((const char *)(uintptr_t)lang), w->used, &used))
        return false;
    w->used = used;
    return true;
}

bool ff_vive_mkv_tag_assign(uint64_t host, uint64_t value)
{
    MkvTagWriter *w = mkv_tag_writer(host);
    av_dict_set(w->metadata, w->key, (const char *)(uintptr_t)value, 0);
    return true;
}

static void matroska_convert_tag(AVFormatContext *, EbmlList *, AVDictionary **, char *);

bool ff_vive_mkv_tag_descend(uint64_t host, uint64_t row)
{
    MkvTagWriter *w = mkv_tag_writer(host);
    matroska_convert_tag(w->ctx, &((MatroskaTag *)(uintptr_t)row)->sub, w->metadata, w->key);
    return true;
}

bool ff_vive_mkv_tag_convert(uint64_t host)
{
    ff_metadata_conv(mkv_tag_writer(host)->metadata, NULL, ff_mkv_metadata_conv);
    return true;
}

bool ff_vive_mkv_tag_missing(uint64_t host)
{
    av_log(mkv_tag_writer(host)->ctx, AV_LOG_WARNING, "Skipping invalid tag with no TagName.\n");
    return true;
}

bool ff_vive_mkv_tag_group(uint64_t ctx, uint64_t i, uint64_t *row, uint64_t *attachment,
                           uint64_t *chapter, uint64_t *track, uint64_t *prefix)
{
    MatroskaTags *t = (MatroskaTags *)mkv_tag_demux(ctx)->tags.elem + i;
    *row = (uintptr_t)&t->tag;
    *attachment = t->target.attachuid;
    *chapter = t->target.chapteruid;
    *track = t->target.trackuid;
    *prefix = (uintptr_t)t->target.type;
    return true;
}

bool ff_vive_mkv_tag_candidates(uint64_t ctx, uint64_t kind, uint64_t *count)
{
    MatroskaDemuxContext *m = mkv_tag_demux(ctx);
    *count = kind == 0 ? m->attachments.nb_elem : kind == 1 ? m->chapters.nb_elem : m->tracks.nb_elem;
    return true;
}

bool ff_vive_mkv_tag_candidate(uint64_t ctx, uint64_t kind, uint64_t i, uint64_t *id, uint64_t *meta)
{
    MatroskaDemuxContext *m = mkv_tag_demux(ctx);
    if (kind == 0) {
        MatroskaAttachment *a = (MatroskaAttachment *)m->attachments.elem + i;
        *id = a->uid;
        *meta = a->stream ? (uintptr_t)&a->stream->metadata : 0;
    } else if (kind == 1) {
        MatroskaChapter *c = (MatroskaChapter *)m->chapters.elem + i;
        *id = c->uid;
        *meta = c->chapter ? (uintptr_t)&c->chapter->metadata : 0;
    } else {
        MatroskaTrack *t = (MatroskaTrack *)m->tracks.elem + i;
        *id = t->uid;
        *meta = t->stream ? (uintptr_t)&t->stream->metadata : 0;
    }
    return true;
}

bool ff_vive_mkv_tag_apply(uint64_t ctx, uint64_t row, uint64_t meta, uint64_t prefix)
{
    matroska_convert_tag(mkv_tag_demux(ctx)->ctx, (EbmlList *)(uintptr_t)row,
                         (AVDictionary **)(uintptr_t)meta, (char *)(uintptr_t)prefix);
    return true;
}

bool ff_vive_mkv_tag_missing_target(uint64_t ctx, uint64_t kind, uint64_t i, uint64_t id)
{
    const char *name = kind == 0 ? "attachment" : kind == 1 ? "chapter" : "track";
    av_log(mkv_tag_demux(ctx)->ctx, AV_LOG_WARNING, "The tags at index %d refer to a non-existent %s %"PRId64".\n",
           (int)i, name, (int64_t)id);
    return true;
}
