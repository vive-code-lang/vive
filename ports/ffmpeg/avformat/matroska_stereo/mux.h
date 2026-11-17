/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_mkv_stereo.h>
typedef struct FFMkvStereoMux {
    AVFormatContext *format;
    const AVCodecParameters *par;
    const AVStream *stream;
    EbmlWriter *writer;
} FFMkvStereoMux;

bool ff_vive_mkst_metadata(uint64_t raw, uint64_t stream, uint64_t *value)
{
    FFMkvStereoMux *job = (void *)(uintptr_t)raw;
    const AVDictionary *dict = stream ? job->stream->metadata : job->format->metadata;
    const AVDictionaryEntry *tag = av_dict_get(dict, "stereo_mode", NULL, 0);
    *value = tag ? (uintptr_t)tag->value : 0;
    return true;
}
bool ff_vive_mkst_match(uint64_t tag, uint64_t mode, uint64_t *matches)
{
    *matches = !strcmp((const char *)(uintptr_t)tag, ff_matroska_video_stereo_mode[mode]);
    return true;
}
bool ff_vive_mkst_number(uint64_t tag, uint64_t *number)
{
    *number = strtol((const char *)(uintptr_t)tag, NULL, 0);
    return true;
}
bool ff_vive_mkst_data(uint64_t raw, uint64_t *present, uint64_t *type, uint64_t *flags)
{
    FFMkvStereoMux *job = (void *)(uintptr_t)raw;
    const AVPacketSideData *sd = av_packet_side_data_get(job->par->coded_side_data, job->par->nb_coded_side_data,
                                                          AV_PKT_DATA_STEREO3D);
    const AVStereo3D *stereo = sd ? (const AVStereo3D *)sd->data : NULL;
    *present = !!stereo;
    *type = stereo ? (unsigned)stereo->type : 0;
    *flags = stereo ? (unsigned)stereo->flags : 0;
    return true;
}
bool ff_vive_mkst_emit(uint64_t raw, uint64_t mode)
{
    FFMkvStereoMux *job = (void *)(uintptr_t)raw;
    ebml_writer_add_uint(job->writer, MATROSKA_ID_VIDEOSTEREOMODE, mode);
    return true;
}
bool ff_vive_mkst_error(uint64_t raw, uint64_t webm)
{
    FFMkvStereoMux *job = (void *)(uintptr_t)raw;
    av_log(job->format, AV_LOG_ERROR, "The specified stereo mode is not valid%s.\n", webm ? " for WebM" : "");
    return true;
}
static int mkv_write_stereo_mode(AVFormatContext *s, EbmlWriter *writer, const AVCodecParameters *par,
                                 const AVStream *st, int is_webm, int *h_width, int *h_height)
{
    FFMkvStereoMux job = { s, par, st, writer };
    uint64_t status, width, height;
    vive_mkv_write_stereo((uintptr_t)&job, is_webm, (uint64_t)(int64_t)AVERROR(EINVAL), &status, &width, &height);
    *h_width = width; *h_height = height;
    return (int64_t)status;
}
