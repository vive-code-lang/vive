/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked input setup. */

bool vds_name_byte(uint64_t text, uint64_t index, uint64_t *value)
{
    *value = ((const unsigned char *)(uintptr_t)text)[index];
    return true;
}

bool vds_name_reserved(uint64_t name, uint64_t *yes)
{
    *yes = is_windows_reserved_device_name((const char *)(uintptr_t)name);
    return true;
}

bool vds_attachment_size(uint64_t stream, uint64_t *size)
{
    *size = ((InputStream *)(uintptr_t)stream)->st->codecpar->extradata_size;
    return true;
}

bool vds_attachment_tag(uint64_t stream, uint64_t *text)
{
    AVStream *st = ((InputStream *)(uintptr_t)stream)->st;
    const AVDictionaryEntry *e = av_dict_get(st->metadata, "filename", NULL, 0);
    *text = (uintptr_t)(e ? e->value : NULL);
    return true;
}

bool vds_attachment_safe(uint64_t name, uint64_t *yes)
{
    *yes = safe_filename((const char *)(uintptr_t)name, 0);
    return true;
}

bool vds_attachment_overwrite(uint64_t name, uint64_t *code)
{
    *code = assert_file_overwrite((const char *)(uintptr_t)name);
    return true;
}

bool vds_attachment_open(uint64_t name, uint64_t *file, uint64_t *code)
{
    AVIOContext *out = NULL;
    *code = avio_open2(&out, (const char *)(uintptr_t)name, AVIO_FLAG_WRITE, &int_cb, NULL);
    *file = (uintptr_t)out;
    return true;
}

bool vds_attachment_write(uint64_t stream, uint64_t file)
{
    const AVCodecParameters *par = ((InputStream *)(uintptr_t)stream)->st->codecpar;
    avio_write((AVIOContext *)(uintptr_t)file, par->extradata, par->extradata_size);
    return true;
}

bool vds_attachment_close(uint64_t file, uint64_t *code)
{
    *code = avio_close((AVIOContext *)(uintptr_t)file);
    return true;
}

bool vds_attachment_log(uint64_t stream, uint64_t event, uint64_t name)
{
    InputStream *ist = (InputStream *)(uintptr_t)stream;
    const char *filename = (const char *)(uintptr_t)name;
    switch (event) {
    case 0: av_log(ist, AV_LOG_WARNING, "No extradata to dump.\n"); break;
    case 1: av_log(ist, AV_LOG_ERROR, "Filename %s is unsafe\n", filename); break;
    case 2: av_log(ist, AV_LOG_FATAL, "No filename specified and no 'filename' tag"); break;
    case 3: av_log(ist, AV_LOG_FATAL, "Could not open file %s for writing.\n", filename); break;
    default: av_log(ist, AV_LOG_INFO, "Wrote attachment (%d bytes) to '%s'\n",
                    ist->st->codecpar->extradata_size, filename);
    }
    return true;
}
