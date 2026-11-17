/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include "libavformat/avformat.h"
#include "libavformat/matroska.h"
#include "libavutil/stereo3d.h"

void mkst_read(uint64_t mode, size_t limit, int prior);
void mkst_write(const char *stream, const char *file, int kind, int flags, int webm);

#if defined(MKST_READ)
#include "libavformat/matroskadec.c"

void mkst_read(uint64_t mode, size_t limit, int prior)
{
    AVFormatContext *fc = avformat_alloc_context();
    AVStream *st = avformat_new_stream(fc, NULL);
    int w = 1, h = 1, tag = 0, ret = 0;
    if (prior)
        av_packet_side_data_new(&st->codecpar->coded_side_data, &st->codecpar->nb_coded_side_data, AV_PKT_DATA_STRINGS_METADATA, 8, 0);
    av_max_alloc(limit);
#if CONFIG_LIBVIVE_MKV_STEREO
    FFMkvStereoRead r = mkv_stereo_layout(mode);
    w = r.width; h = r.height; tag = r.tag;
    ret = mkv_attach_stereo(st, r);
#else
    if (mode && mode < MATROSKA_VIDEO_STEREOMODE_TYPE_NB) {
        mkv_stereo_mode_display_mul(mode, &w, &h);
        tag = 1;
    }
    if (mode < MATROSKA_VIDEO_STEREOMODE_TYPE_NB && mode != MATROSKA_VIDEO_STEREOMODE_TYPE_ANAGLYPH_CYAN_RED &&
        mode != MATROSKA_VIDEO_STEREOMODE_TYPE_ANAGLYPH_GREEN_MAG)
        ret = mkv_stereo3d_conv(st, mode);
#endif
    av_max_alloc(SIZE_MAX);
    const AVPacketSideData *sd = av_packet_side_data_get(st->codecpar->coded_side_data, st->codecpar->nb_coded_side_data,
                                                         AV_PKT_DATA_STEREO3D);
    printf("read %"PRIu64" %zu %d %d %d %d %s %d ", mode, limit, prior, ret, w, h,
           tag ? ff_matroska_video_stereo_mode[mode] : "-", st->codecpar->nb_coded_side_data);
    if (sd)
        for (size_t j = 0; j < sd->size; j++) printf("%02x", sd->data[j]);
    putchar('\n');
    avformat_free_context(fc);
}
#elif defined(MKST_WRITE)
#include "libavformat/matroskaenc.c"
static const char *spelling(const char *value) { return value ? value : "(absent)"; }

void mkst_write(const char *stream, const char *file, int kind, int flags, int webm)
{
    AVFormatContext *fc = avformat_alloc_context();
    AVStream *st = avformat_new_stream(fc, NULL);
    AVStereo3D stereo = { .type = kind, .flags = flags };
    AVPacketSideData sd = { .type = AV_PKT_DATA_STEREO3D, .data = (uint8_t *)&stereo, .size = sizeof(stereo) };
    AVCodecParameters par = { .coded_side_data = &sd, .nb_coded_side_data = kind != -1 };
    EBML_WRITER(MAX_STEREO_MODE_ELEMS);
    int width = -7, height = -9;
    if (stream) av_dict_set(&st->metadata, "stereo_mode", stream, 0);
    if (file)   av_dict_set(&fc->metadata, "stereo_mode", file, 0);
    printf("write %s %s %d %d %d ", spelling(stream), spelling(file), kind, flags, webm);
    errno = 0;
    int ret = mkv_write_stereo_mode(fc, &writer, &par, st, webm, &width, &height);
    int e = errno;
    printf("%d %d %d %u %d", ret, width, height, writer.nb_elements, e);
    if (writer.nb_elements) printf(" %x %"PRIu64, elements[0].id, elements[0].priv.uint);
    putchar('\n');
    avformat_free_context(fc);
}
#else
static void capture(void *p, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_ERROR) vprintf(fmt, args);
}
int main(void)
{
    const uint64_t modes[] = { 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,1ULL << 32,UINT64_MAX };
    const size_t limits[] = { 0, 8, 31, sizeof(AVStereo3D), sizeof(AVStereo3D) + 1, SIZE_MAX };
    const char *values[] = { "", "garbage", "0xA", "  -1", "013", "08", "11foo", "15", "99999999999999999999999",
                             "left_right_suffix", " 0x0c", "BLOCK_LR" };
    av_log_set_callback(capture);
    for (int i = 0; i < FF_ARRAY_ELEMS(modes); i++)
        for (int j = 0; j < FF_ARRAY_ELEMS(limits); j++)
            for (int prior = 0; prior <= 1; prior++) mkst_read(modes[i], limits[j], prior);
    for (int webm = 0; webm <= 1; webm++) {
        for (int kind = -2; kind <= 10; kind++)
            for (int flags = -1; flags <= 3; flags++) mkst_write(NULL, NULL, kind, flags, webm);
        for (int i = 0; i < MATROSKA_VIDEO_STEREOMODE_TYPE_NB; i++) {
            mkst_write(ff_matroska_video_stereo_mode[i], "invalid", 2, 1, webm);
            mkst_write(NULL, ff_matroska_video_stereo_mode[i], 3, 1, webm);
        }
        for (int i = 0; i < FF_ARRAY_ELEMS(values); i++) mkst_write(values[i], "left_right", 0, 0, webm);
    }
}
#endif
