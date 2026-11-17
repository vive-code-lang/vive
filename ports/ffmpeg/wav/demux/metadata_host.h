/* SPDX-License-Identifier: LGPL-2.1-or-later */

bool ff_vive_wd_bext_alloc(uint64_t bytes, uint64_t *area)
{
    *area = (uintptr_t)av_malloc(bytes);
    return true;
}

bool ff_vive_wd_bext_history_read(uint64_t ctx, uint64_t area, uint64_t size, uint64_t *rc)
{
    *rc = ffio_read_size(wd_format(ctx)->pb, (uint8_t *)(uintptr_t)area, size);
    return true;
}

bool ff_vive_wd_bext_free(uint64_t area)
{
    av_free((void *)(uintptr_t)area);
    return true;
}

bool ff_vive_wd_bext_history_set(uint64_t ctx, uint64_t area, uint64_t size, uint64_t *rc)
{
    char *history = (char *)(uintptr_t)area;
    history[size] = 0;
    *rc = av_dict_set(&wd_format(ctx)->metadata, "coding_history", history, AV_DICT_DONT_STRDUP_VAL);
    return true;
}

bool ff_vive_wd_chapter(uint64_t ctx, uint64_t id, uint64_t rate, uint64_t offset, uint64_t *chapter)
{
    *chapter = (uintptr_t)avpriv_new_chapter(wd_format(ctx), id, (AVRational){1, rate},
                                             offset, AV_NOPTS_VALUE, NULL);
    return true;
}

bool ff_vive_wd_chapters(uint64_t ctx, uint64_t *count)
{
    *count = wd_format(ctx)->nb_chapters;
    return true;
}

bool ff_vive_wd_chapter_id(uint64_t ctx, uint64_t i, uint64_t *id)
{
    *id = wd_format(ctx)->chapters[i]->id;
    return true;
}

bool ff_vive_wd_info(uint64_t ctx, uint64_t size)
{
    ff_read_riff_info(wd_format(ctx), size);
    return true;
}

bool ff_vive_wd_id3_read(uint64_t ctx, uint64_t *object)
{
    ID3v2ExtraMeta *extra;
    ff_id3v2_read(wd_format(ctx), ID3v2_DEFAULT_MAGIC, &extra, 0);
    *object = (uintptr_t)extra;
    return true;
}

bool ff_vive_wd_id3_apic(uint64_t ctx, uint64_t extra)
{
    ff_id3v2_parse_apic(wd_format(ctx), (ID3v2ExtraMeta *)(uintptr_t)extra);
    return true;
}

bool ff_vive_wd_id3_chapters(uint64_t ctx, uint64_t extra)
{
    ff_id3v2_parse_chapters(wd_format(ctx), (ID3v2ExtraMeta *)(uintptr_t)extra);
    return true;
}

bool ff_vive_wd_id3_priv(uint64_t ctx, uint64_t extra)
{
    ff_id3v2_parse_priv(wd_format(ctx), (ID3v2ExtraMeta *)(uintptr_t)extra);
    return true;
}

bool ff_vive_wd_id3_free(uint64_t object)
{
    ID3v2ExtraMeta *extra = (ID3v2ExtraMeta *)(uintptr_t)object;
    ff_id3v2_free_extra_meta(&extra);
    return true;
}

bool ff_vive_wd_metadata(uint64_t ctx, uint64_t riff)
{
    ff_metadata_conv_ctx(wd_format(ctx), NULL, riff ? ff_riff_info_conv : wav_metadata_conv);
    return true;
}

bool ff_vive_wd_bext_read(uint64_t ctx, uint64_t size, uint8_t *dst, size_t capacity, uint64_t *rc)
{
    *rc = ffio_read_size(wd_format(ctx)->pb, dst, size);
    return true;
}

bool ff_vive_wd_bext_set(uint64_t ctx, uint64_t key, uint64_t offset, const uint8_t *data,
                         size_t capacity, uint64_t *status)
{
    static const char *const keys[] = { "description", "originator", "originator_reference",
                                       "origination_date", "origination_time", "time_reference", "umid" };
    *status = av_dict_set(&wd_format(ctx)->metadata, keys[key], (const char *)data + offset, 0);
    return true;
}

bool ff_vive_wd_label_read(uint64_t io, uint64_t len, uint8_t *text, size_t capacity)
{
    avio_get_str(wd_io(io), len, (char *)text, capacity);
    return true;
}

bool ff_vive_wd_label_set(uint64_t ctx, uint64_t i, const uint8_t *text, size_t capacity)
{
    av_dict_set(&wd_format(ctx)->chapters[i]->metadata, "title", (const char *)text, 0);
    return true;
}
