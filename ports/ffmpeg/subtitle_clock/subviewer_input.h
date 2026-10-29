/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SubViewerInput {
    AVFormatContext *format;
    AVStream *stream;
    AVPacket *packet;
    AVBPrint header;
    char line[2048];
    size_t length;
} SubViewerInput;

bool ff_vive_sv_stream(uint64_t job)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    sv->stream = avformat_new_stream(sv->format, NULL);
    return sv->stream != NULL;
}

bool ff_vive_sv_seekback(uint64_t job, uint64_t size, uint64_t *answer)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    *answer = (int64_t)ffio_ensure_seekback(sv->format->pb, size);
    return true;
}

bool ff_vive_sv_prefix(uint64_t job, uint64_t *tag)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    *tag = avio_rb24(sv->format->pb);
    return true;
}

bool ff_vive_sv_rewind(uint64_t job)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    avio_seek(sv->format->pb, -3, SEEK_CUR);
    return true;
}

bool ff_vive_sv_begin(uint64_t job, uint64_t ticks)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    avpriv_set_pts_info(sv->stream, 64, 1, ticks);
    sv->stream->codecpar->codec_type = AVMEDIA_TYPE_SUBTITLE;
    sv->stream->codecpar->codec_id = AV_CODEC_ID_SUBVIEWER;
    av_bprint_init(&sv->header, 0, AV_BPRINT_SIZE_UNLIMITED);
    return true;
}

bool ff_vive_sv_line(uint64_t job, uint64_t *raw, uint64_t *kind, uint64_t *pts, uint64_t *duration)
{
    static const uint8_t tags[] =
        "[br][COLF][SIZE][FONT][STYLE][END INFORMATION][SUBTITLE][INFORMATION]";
    SubViewerInput *sv = (void *)(uintptr_t)job;
    uint64_t n, effect;
    *raw = avio_feof(sv->format->pb) ? 0 : ff_get_line(sv->format->pb, sv->line, sizeof(sv->line));
    if (!*raw) {
        *kind = *pts = *duration = 0;
        return true;
    }
    if (!vive_subviewer_line((uint8_t *)sv->line, *raw, tags, sizeof(tags)-1, ULONG_MAX,
                             &n, kind, pts, duration, &effect))
        return false;
    subtitle_scan_status(effect);
    sv->line[n] = 0;
    sv->length = n;
    return true;
}

bool ff_vive_sv_stored(uint64_t job, uint64_t *found)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    *found = sv->stream->codecpar->extradata != NULL;
    return true;
}

bool ff_vive_sv_append(uint64_t job)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    av_bprintf(&sv->header, "%s\n", sv->line);
    return true;
}

bool ff_vive_sv_extradata(uint64_t job, uint64_t *status)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    *status = (int64_t)ff_bprint_to_codecpar_extradata(sv->stream->codecpar, &sv->header);
    return true;
}

bool ff_vive_sv_metadata(uint64_t job)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    uint8_t key[32], value[128];
    if (!vive_subviewer_metadata((uint8_t *)sv->line, sv->length, key, sizeof(key), value, sizeof(value)))
        return false;
    av_dict_set(&sv->format->metadata, (char *)key, (char *)value, 0);
    return true;
}

bool ff_vive_sv_tell(uint64_t job)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    avio_tell(sv->format->pb);
    return true;
}

bool ff_vive_sv_insert(uint64_t job, uint64_t newline, uint64_t merge)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    SubViewerContext *ctx = sv->format->priv_data;
    sv->packet = ff_subtitles_queue_insert(&ctx->q, newline ? "\n" : sv->line,
                                           newline ? 1 : sv->length, merge);
    return sv->packet != NULL;
}

bool ff_vive_sv_stamp(uint64_t job, uint64_t pos, uint64_t pts, uint64_t duration)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    sv->packet->pos = (int64_t)pos;
    sv->packet->pts = (int64_t)pts;
    sv->packet->duration = (int64_t)duration;
    return true;
}

bool ff_vive_sv_finalize(uint64_t job)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    SubViewerContext *ctx = sv->format->priv_data;
    ff_subtitles_queue_finalize(sv->format, &ctx->q);
    return true;
}

bool ff_vive_sv_free(uint64_t job)
{
    SubViewerInput *sv = (void *)(uintptr_t)job;
    av_bprint_finalize(&sv->header, NULL);
    return true;
}

static int subviewer_read_header(AVFormatContext *s)
{
    SubViewerInput sv;
    uint64_t status;
    sv.format = s;
    return vive_subviewer_header((uintptr_t)&sv, (int64_t)AVERROR_INVALIDDATA,
                                (int64_t)AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}
