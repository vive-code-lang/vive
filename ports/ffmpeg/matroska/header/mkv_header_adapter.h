/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_header.h"

typedef struct MkvHeaderInput {
    MatroskaDemuxContext *demux;
    AVFormatContext *format;
    FFFormatContext *storage;
    Ebml ebml;
} MkvHeaderInput;

static MkvHeaderInput *mkv_h(uint64_t host) { return (MkvHeaderInput *)(uintptr_t)host; }

bool ff_vive_mkv_h_ebml(uint64_t host, uint64_t *rc, uint64_t *kind, uint64_t *version,
                         uint64_t *width, uint64_t *id_width, uint64_t *docs, uint64_t *explode)
{
    MkvHeaderInput *h = mkv_h(host);
    Ebml *e = &h->ebml;
    int res = ebml_parse(h->demux, ebml_syntax, e);
    *rc = res;
    *kind = 0;
    *version = e->version;
    *width = e->max_size;
    *id_width = e->id_length;
    *docs = e->doctype_version;
    *explode = h->format->error_recognition & AV_EF_EXPLODE;
    return res || !e->doctype || vive_mkv_header_doc_type((const uint8_t *)e->doctype, strlen(e->doctype), kind);
}

bool ff_vive_mkv_h_release(uint64_t host)
{
    ebml_free(ebml_syntax, &mkv_h(host)->ebml);
    return true;
}

bool ff_vive_mkv_h_log(uint64_t host, uint64_t event)
{
    MkvHeaderInput *h = mkv_h(host);
    Ebml *e = &h->ebml;
    if (event == 0) av_log(h->format, AV_LOG_ERROR, "EBML header parsing failed\n");
    else if (event == 1) avpriv_report_missing_feature(h->format, "EBML version %"PRIu64", doctype %s, doc version %"PRIu64,
                                                      e->version, e->doctype, e->doctype_version);
    else if (event == 2) av_log(h->format, AV_LOG_WARNING, "EBML header using unsupported features\n"
                              "(EBML version %"PRIu64", doctype %s, doc version %"PRIu64")\n",
                              e->version, e->doctype, e->doctype_version);
    else av_log(h->format, AV_LOG_WARNING, "Unknown EBML doctype '%s'\n", e->doctype);
    return true;
}

bool ff_vive_mkv_h_start(uint64_t host, uint64_t webm)
{
    MkvHeaderInput *h = mkv_h(host);
    h->demux->is_webm = webm;
    h->demux->pkt = h->storage->parse_pkt;
    return true;
}

bool ff_vive_mkv_h_tell(uint64_t host, uint64_t *position)
{
    *position = avio_tell(mkv_h(host)->format->pb);
    return true;
}

bool ff_vive_mkv_h_segment(uint64_t host, uint64_t top, uint64_t *status)
{
    MatroskaDemuxContext *m = mkv_h(host)->demux;
    *status = ebml_parse(m, top ? matroska_segments : matroska_segment, m);
    return true;
}

bool ff_vive_mkv_h_resync(uint64_t host, uint64_t pos, uint64_t *status)
{
    *status = matroska_resync(mkv_h(host)->demux, pos);
    return true;
}

bool ff_vive_mkv_h_id(uint64_t host, uint64_t *id) { *id = mkv_h(host)->demux->current_id; return true; }
bool ff_vive_mkv_h_offset(uint64_t host, uint64_t pos) { mkv_h(host)->storage->data_offset = pos; return true; }
bool ff_vive_mkv_h_seekhead(uint64_t host) { matroska_execute_seekhead(mkv_h(host)->demux); return true; }

bool ff_vive_mkv_h_times(uint64_t host, uint64_t *scale, uint64_t *duration)
{
    MatroskaDemuxContext *m = mkv_h(host)->demux;
    *scale = m->time_scale;
    *duration = av_double2int(m->duration);
    return true;
}

bool ff_vive_mkv_h_scale(uint64_t host, uint64_t value) { mkv_h(host)->demux->time_scale = value; return true; }
bool ff_vive_mkv_h_erase_duration(uint64_t host) { mkv_h(host)->demux->duration = 0; return true; }
bool ff_vive_mkv_h_duration(uint64_t host, uint64_t value) { mkv_h(host)->format->duration = value; return true; }

bool ff_vive_mkv_h_metadata(uint64_t host, uint64_t *date_size)
{
    MkvHeaderInput *h = mkv_h(host);
    av_dict_set(&h->format->metadata, "title", h->demux->title, 0);
    av_dict_set(&h->format->metadata, "encoder", h->demux->muxingapp, 0);
    *date_size = h->demux->date_utc.size;
    return true;
}

bool ff_vive_mkv_h_recorded_date(uint64_t host, uint64_t *date)
{
    *date = AV_RB64(mkv_h(host)->demux->date_utc.data);
    return true;
}

bool ff_vive_mkv_h_creation(uint64_t host, uint64_t stamp)
{
    ff_dict_set_timestamp(&mkv_h(host)->format->metadata, "creation_time", (int64_t)stamp);
    return true;
}

bool ff_vive_mkv_h_tracks(uint64_t host, uint64_t *status)
{
    *status = matroska_parse_tracks(mkv_h(host)->format);
    return true;
}

bool ff_vive_mkv_h_attachments(uint64_t host, uint64_t *status)
{
    return vive_mkv_header_attachments(host, mkv_h(host)->demux->attachments.nb_elem, status);
}

bool ff_vive_mkv_h_attachment(uint64_t host, uint64_t i, uint64_t *row, uint64_t *filename,
                              uint64_t *mime, uint64_t *data, uint64_t *size)
{
    MatroskaAttachment *a = (MatroskaAttachment *)mkv_h(host)->demux->attachments.elem + i;
    *row = (uintptr_t)a;
    *filename = (uintptr_t)a->filename;
    *mime = (uintptr_t)a->mime;
    *data = (uintptr_t)a->bin.data;
    *size = a->bin.size;
    return true;
}

bool ff_vive_mkv_h_bad_attachment(uint64_t host)
{
    av_log(mkv_h(host)->format, AV_LOG_ERROR, "incomplete attachment\n");
    return true;
}

bool ff_vive_mkv_h_stream_new(uint64_t host, uint64_t *stream)
{
    *stream = (uintptr_t)avformat_new_stream(mkv_h(host)->format, NULL);
    return true;
}

bool ff_vive_mkv_h_stream_meta(uint64_t row, uint64_t stream)
{
    MatroskaAttachment *a=(MatroskaAttachment *)(uintptr_t)row;
    AVStream *st=(AVStream *)(uintptr_t)stream;
    av_dict_set(&st->metadata, "filename", a->filename, 0);
    av_dict_set(&st->metadata, "mimetype", a->mime, 0);
    if (a->description) av_dict_set(&st->metadata, "title", a->description, 0);
    return true;
}

bool ff_vive_mkv_h_mime_name(uint64_t row, uint64_t image, uint64_t i, uint64_t *codec, uint64_t *matches)
{
    MatroskaAttachment *a = (MatroskaAttachment *)(uintptr_t)row;
    const CodecMime *entry = (image ? mkv_image_mime_tags : mkv_mime_tags) + i;
    *codec = entry->id;
    *matches = 0;
    if (entry->id == AV_CODEC_ID_NONE) return true;
    return vive_mkv_header_matches((const uint8_t *)a->mime, strlen(a->mime),
                                   (const uint8_t *)entry->str, strlen(entry->str), matches);
}

bool ff_vive_mkv_h_associate(uint64_t row, uint64_t stream, uint64_t codec)
{
    MatroskaAttachment *a = (MatroskaAttachment *)(uintptr_t)row;
    AVStream *st = (AVStream *)(uintptr_t)stream;
    st->codecpar->codec_id = codec;
    a->stream = st;
    return true;
}

bool ff_vive_mkv_h_picture(uint64_t host, uint64_t row, uint64_t stream, uint64_t *status)
{
    MatroskaAttachment *a=(MatroskaAttachment *)(uintptr_t)row;
    *status = ff_add_attached_pic(mkv_h(host)->format, (AVStream *)(uintptr_t)stream, NULL, &a->bin.buf, 0);
    return true;
}

bool ff_vive_mkv_h_blob(uint64_t row, uint64_t stream, uint64_t *status)
{
    MatroskaAttachment *a=(MatroskaAttachment *)(uintptr_t)row;
    AVCodecParameters *p=((AVStream *)(uintptr_t)stream)->codecpar;
    p->codec_type = AVMEDIA_TYPE_ATTACHMENT;
    *status = ff_alloc_extradata(p, a->bin.size);
    return *status || vive_mkv_header_copy_bytes(a->bin.data, a->bin.size, p->extradata, p->extradata_size);
}

bool ff_vive_mkv_h_codec(uint64_t stream, uint64_t codec)
{
    ((AVStream *)(uintptr_t)stream)->codecpar->codec_id = codec;
    return true;
}

bool ff_vive_mkv_h_chapters(uint64_t host) { return vive_mkv_header_chapters(host, mkv_h(host)->demux->chapters.nb_elem); }

bool ff_vive_mkv_h_chapter(uint64_t host, uint64_t i, uint64_t *row, uint64_t *uid, uint64_t *start)
{
    MatroskaChapter *c=(MatroskaChapter *)mkv_h(host)->demux->chapters.elem + i;
    *row=(uintptr_t)c;
    *uid=c->uid;
    *start=c->start;
    return true;
}

bool ff_vive_mkv_h_new_chapter(uint64_t host, uint64_t row)
{
    MatroskaChapter *c=(MatroskaChapter *)(uintptr_t)row;
    c->chapter=avpriv_new_chapter(mkv_h(host)->format,c->uid,(AVRational){1,1000000000},c->start,c->end,c->title);
    return true;
}

bool ff_vive_mkv_h_indices(uint64_t host) { matroska_add_index_entries(mkv_h(host)->demux); return true; }
bool ff_vive_mkv_h_tags(uint64_t host) { matroska_convert_tags(mkv_h(host)->format); return true; }
