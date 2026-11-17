/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ape_tag_exports.h"
#include "libavutil/intreadwrite.h"

typedef struct ApeTagInput {
    AVFormatContext *s;
    AVStream *stream;
    uint8_t filename[1024], *value;
} ApeTagInput;

static inline ApeTagInput *tag_input(uint64_t id) { return (ApeTagInput *)(uintptr_t)id; }
static inline AVIOContext *tag_reader(uint64_t id) { return tag_input(id)->s->pb; }
bool ff_vat_size(uint64_t id, uint64_t *v) { *v = avio_size(tag_reader(id)); return true; }
bool ff_vat_seek(uint64_t id, uint64_t pos) { avio_seek(tag_reader(id), pos, SEEK_SET); return true; }
bool ff_vat_read32(uint64_t id, uint64_t *v) { *v = avio_rl32(tag_reader(id)); return true; }
bool ff_vat_read8(uint64_t id, uint64_t *v) { *v = avio_r8(tag_reader(id)); return true; }
bool ff_vat_signature(uint64_t id, uint64_t *complete, uint64_t *magic)
{
    uint8_t buf[8];
    *complete = avio_read(tag_reader(id), buf, sizeof(buf)) == sizeof(buf);
    *magic = *complete ? AV_RB64(buf) : 0;
    return true;
}

bool ff_vat_key_log(uint64_t id, const uint8_t *key, size_t size, uint64_t skipped)
{
    av_log(tag_input(id)->s, AV_LOG_WARNING, skipped ? "Skipping binary tag '%s'.\n" : "Invalid APE tag key '%s'.\n", key);
    return true;
}
bool ff_vat_log(uint64_t id, uint64_t event, uint64_t n)
{
    AVFormatContext *s = tag_input(id)->s;
    switch (event) {
    case 1: av_log(s, AV_LOG_ERROR, "APE tag size too large.\n"); break;
    case 2: av_log(s, AV_LOG_ERROR, "Error reading cover art.\n"); break;
    case 3: av_log(s, AV_LOG_ERROR, "Unsupported tag version. (>=%d)\n", APE_TAG_VERSION); break;
    case 4: av_log(s, AV_LOG_ERROR, "Tag size is way too big\n"); break;
    case 5: av_log(s, AV_LOG_ERROR, "Invalid tag size %"PRIu32".\n", (uint32_t)n); break;
    case 6: av_log(s, AV_LOG_ERROR, "Too many tag fields (%"PRIu32")\n", (uint32_t)n); break;
    case 7: av_log(s, AV_LOG_ERROR, "APE Tag is a header\n"); break;
    }
    return true;
}

bool ff_vat_stream(uint64_t id, uint64_t *made)
{
    ApeTagInput *r = tag_input(id);
    *made = !!(r->stream = avformat_new_stream(r->s, NULL));
    return true;
}
bool ff_vat_filename(uint64_t id, uint64_t size, uint64_t *read)
{
    ApeTagInput *r = tag_input(id);
    *read = avio_get_str(r->s->pb, size, r->filename, sizeof(r->filename));
    return true;
}
bool ff_vat_store_filename(uint64_t id, const uint8_t *key, size_t size)
{
    ApeTagInput *r = tag_input(id);
    av_dict_set(&r->stream->metadata, key, r->filename, 0);
    return true;
}
bool ff_vat_image(uint64_t id, uint64_t *v) { *v = ff_guess_image2_codec(tag_input(id)->filename); return true; }
bool ff_vat_picture(uint64_t id, uint64_t size, uint64_t *ret)
{
    ApeTagInput *r = tag_input(id);
    *ret = ff_add_attached_pic(r->s, r->stream, r->s->pb, NULL, size);
    return true;
}
bool ff_vat_set_codec(uint64_t id, uint64_t codec)
{ tag_input(id)->stream->codecpar->codec_id = codec; return true; }
bool ff_vat_extra(uint64_t id, uint64_t size, uint64_t *ret)
{
    ApeTagInput *r = tag_input(id);
    *ret = ff_get_extradata(r->s, r->stream->codecpar, r->s->pb, size);
    return true;
}
bool ff_vat_attachment(uint64_t id)
{ tag_input(id)->stream->codecpar->codec_type = AVMEDIA_TYPE_ATTACHMENT; return true; }
bool ff_vat_reserve(uint64_t id, uint64_t size, uint64_t *made)
{ *made = !!(tag_input(id)->value = av_malloc(size)); return true; }
bool ff_vat_value(uint64_t id, uint64_t size, uint64_t *ret)
{
    ApeTagInput *r = tag_input(id);
    *ret = avio_read(r->s->pb, r->value, size);
    return true;
}
bool ff_vat_free_value(uint64_t id) { av_freep(&tag_input(id)->value); return true; }
bool ff_vat_store_text(uint64_t id, const uint8_t *key, size_t key_size, uint64_t used)
{
    ApeTagInput *r = tag_input(id);
    r->value[used] = 0;
    av_dict_set(&r->s->metadata, key, r->value, AV_DICT_DONT_STRDUP_VAL);
    r->value = NULL;
    return true;
}
int64_t ff_ape_parse_tag(AVFormatContext *s)
{
    ApeTagInput r = { .s = s };
    uint8_t key[1024];
    uint64_t offset;
    bool ok = vive_ape_tag_read((uintptr_t)&r, key, sizeof(key), AV_INPUT_BUFFER_PADDING_SIZE, &offset);
    av_free(r.value);
    return ok ? (int64_t)offset : 0;
}

typedef struct ApeTagOutput {
    AVFormatContext *s;
    const AVDictionaryEntry *entry;
    AVIOContext *dyn;
    uint8_t *fields;
} ApeTagOutput;
static inline ApeTagOutput *tag_output(uint64_t id) { return (ApeTagOutput *)(uintptr_t)id; }
bool ff_vat_open_writer(uint64_t id, uint64_t *ret)
{ *ret = avio_open_dyn_buf(&tag_output(id)->dyn); return true; }
bool ff_vat_creation_time(uint64_t id) { ff_standardize_creation_time(tag_output(id)->s); return true; }
bool ff_vat_next_item(uint64_t id, uint64_t *present, uint64_t *ascii)
{
    ApeTagOutput *w = tag_output(id);
    w->entry = av_dict_iterate(w->s->metadata, w->entry);
    *present = !!w->entry;
    *ascii = 0;
    if (!w->entry)
        return true;
    return vive_ape_tag_key((const uint8_t *)w->entry->key, strlen(w->entry->key), ascii);
}
bool ff_vat_item_length(uint64_t id, uint64_t *length)
{ *length = (uint32_t)strlen(tag_output(id)->entry->value); return true; }
bool ff_vat_non_ascii(uint64_t id)
{ av_log(tag_output(id)->s, AV_LOG_WARNING, "Non ASCII keys are not allowed\n"); return true; }
bool ff_vat_dynamic_bytes(uint64_t id, const uint8_t *bytes, size_t size)
{ avio_write(tag_output(id)->dyn, bytes, size); return true; }
bool ff_vat_item_text(uint64_t id, uint64_t bytes)
{
    ApeTagOutput *w = tag_output(id);
    avio_put_str(w->dyn, w->entry->key);
    avio_write(w->dyn, w->entry->value, bytes);
    return true;
}
bool ff_vat_dynamic_size(uint64_t id, uint64_t *size)
{
    ApeTagOutput *w = tag_output(id);
    *size = avio_get_dyn_buf(w->dyn, &w->fields);
    return true;
}
bool ff_vat_output_bytes(uint64_t id, const uint8_t *bytes, size_t size)
{ avio_write(tag_output(id)->s->pb, bytes, size); return true; }
bool ff_vat_output_items(uint64_t id, uint64_t size)
{
    ApeTagOutput *w = tag_output(id);
    avio_write(w->s->pb, w->fields, size);
    return true;
}
int ff_ape_write_tag(AVFormatContext *s)
{
    ApeTagOutput w = { .s = s };
    uint8_t record[APE_TAG_FOOTER_BYTES];
    uint64_t status;
    bool ok = vive_ape_tag_write((uintptr_t)&w, record, sizeof(record), &status);
    ffio_free_dyn_buf(&w.dyn);
    return ok ? (int)status : AVERROR_EXTERNAL;
}
