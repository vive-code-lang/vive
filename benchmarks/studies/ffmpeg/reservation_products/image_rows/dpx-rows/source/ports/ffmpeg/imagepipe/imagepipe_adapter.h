/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IMAGEPIPE_ADAPTER_H
#define VIVE_IMAGEPIPE_ADAPTER_H
#include "vive_imagepipe.h"

static int imagepipe_header(AVFormatContext *ctx, AVStream *stream, enum AVPixelFormat pixel)
{
    VideoDemuxData *img = ctx->priv_data;
    AVCodecParameters *par = stream->codecpar;
    uint64_t num, den, publish_rate, codec, video, format, width, height;

    uint64_t count, number, pipe, parsing;
    if (!vive_imagepipe_initial(&count, &number, &pipe, &parsing))
        return AVERROR_INVALIDDATA;
    img->img_count = count;
    img->img_number = number;
    img->is_pipe = pipe;
    ffstream(stream)->need_parsing = parsing;
    if (!vive_imagepipe_clock(img->ts_from_file, HAVE_STRUCT_STAT_ST_MTIM_TV_NSEC,
                              img->framerate.num, img->framerate.den, &num, &den, &publish_rate)) {
        av_log(ctx, AV_LOG_ERROR, "POSIX.1-2008 not supported, nanosecond file timestamps unavailable\n");
        return AVERROR(ENOSYS);
    }
    avpriv_set_pts_info(stream, 64, num, den);
    if (publish_rate)
        stream->avg_frame_rate = stream->r_frame_rate = img->framerate;

    if (!vive_imagepipe_stream(ctx->video_codec_id, ctx->audio_codec_id,
                               ffifmt(ctx->iformat)->raw_codec_id, (uint64_t)(int64_t)pixel,
                               img->width, img->height, &codec, &video, &format, &width, &height))
        return AVERROR_INVALIDDATA;
    par->codec_type = video ? AVMEDIA_TYPE_VIDEO : AVMEDIA_TYPE_AUDIO;
    par->codec_id = (enum AVCodecID)codec;
    par->format = (int32_t)format;
    par->width = (int)width;
    par->height = (int)height;
    return 0;
}

typedef struct ImagePipeRead {
    AVFormatContext *ctx;
    AVPacket *packet;
} ImagePipeRead;

bool ff_vive_img_eof(uint64_t job, uint64_t *eof)
{
    ImagePipeRead *r = (void *)(uintptr_t)job;
    *eof = avio_feof(r->ctx->pb);
    return true;
}

bool ff_vive_img_seek(uint64_t job, uint64_t *pos)
{
    ImagePipeRead *r = (void *)(uintptr_t)job;
    *pos = avio_seek(r->ctx->pb, 0, SEEK_SET);
    return true;
}

bool ff_vive_img_extent(uint64_t job, uint64_t *size)
{
    ImagePipeRead *r = (void *)(uintptr_t)job;
    *size = avio_size(r->ctx->pb);
    return true;
}

bool ff_vive_img_alloc(uint64_t job, uint64_t size, uint64_t *code, uint64_t *pos)
{
    ImagePipeRead *r = (void *)(uintptr_t)job;
    *code = av_new_packet(r->packet, size);
    *pos = *code ? 0 : avio_tell(r->ctx->pb);
    return true;
}

bool ff_vive_img_read(uint64_t job, uint64_t size, uint64_t *count)
{
    ImagePipeRead *r = (void *)(uintptr_t)job;
    *count = avio_read(r->ctx->pb, r->packet->data, size);
    return true;
}

bool ff_vive_img_publish(uint64_t job, uint64_t size, uint64_t pos, uint64_t stream,
                         uint64_t flags, uint64_t count, uint64_t number, uint64_t pts)
{
    ImagePipeRead *r = (void *)(uintptr_t)job;
    VideoDemuxData *s = r->ctx->priv_data;
    AVPacket *pkt = r->packet;
    pkt->size = size;
    pkt->pos = (int64_t)pos;
    pkt->stream_index = stream;
    pkt->flags |= flags;
    memset(pkt->data + pkt->size, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    s->img_count = (int32_t)count;
    s->img_number = (int32_t)number;
    s->pts = (int64_t)pts;
    return true;
}

bool ff_vive_img_dispose(uint64_t job)
{
    ImagePipeRead *r = (void *)(uintptr_t)job;
    av_packet_unref(r->packet);
    return true;
}

static int imagepipe_packet(AVFormatContext *ctx, AVPacket *pkt)
{
    ImagePipeRead read = { ctx, pkt };
    VideoDemuxData *s = ctx->priv_data;
    uint64_t status;
    return vive_imagepipe_read((uintptr_t)&read, ctx->pb->eof_reached, s->loop, s->frame_size,
                               !!ffstream(ctx->streams[0])->parser, s->img_count, s->img_number,
                               s->pts, AVERROR_INVALIDDATA, AVERROR(ERANGE), &status)
           ? (int)(int64_t)status : AVERROR_INVALIDDATA;
}

static int imagepipe_probe(const AVProbeData *p, ViveImagePipeProbe *probe)
{
    uint64_t score;
    return probe(p->buf, (size_t)p->buf_size + AVPROBE_PADDING_SIZE, p->buf_size, &score) ? (int)score : 0;
}

#define VIVE_IMAGEPIPE_PROBE(name) \
    static int name##_probe(const AVProbeData *p) { return imagepipe_probe(p, vive_imagepipe_##name); }
VIVE_IMAGEPIPE_SIGNATURES(VIVE_IMAGEPIPE_PROBE)
#undef VIVE_IMAGEPIPE_PROBE

static int jpegxl_probe(const AVProbeData *p)
{
    int score = imagepipe_probe(p, vive_imagepipe_jpegxl);
    if (score != AVPROBE_SCORE_MAX - 2)
        return score;
#if CONFIG_IMAGE_JPEGXL_PIPE_DEMUXER
    return ff_jpegxl_parse_codestream_header(p->buf, p->buf_size, NULL, 5) < 0 ? 0 : score;
#else
    return 0;
#endif
}

static int png_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_imagepipe_png(p->buf, (size_t)p->buf_size + AVPROBE_PADDING_SIZE, &score) ? score : 0;
}

static int jpegls_probe(const AVProbeData *p)
{
    uint64_t score;
    return p->buf_size >= 0 && vive_imagepipe_jpegls(p->buf, p->buf_size, &score) ? score : 0;
}

static int bmp_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_imagepipe_bmp(p->buf, (size_t)p->buf_size + AVPROBE_PADDING_SIZE, &score) ? score : 0;
}

static int jpeg_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_imagepipe_jpeg(p->buf, (size_t)p->buf_size + AVPROBE_PADDING_SIZE, p->buf_size, &score) ? score : 0;
}

static int imagepipe_pnm_score(const AVProbeData *p, unsigned first, unsigned second)
{
    uint64_t score;
    return vive_imagepipe_pnm(p->buf, (size_t)p->buf_size + AVPROBE_PADDING_SIZE, first, second, &score) ? score : 0;
}

static int pbm_probe(const AVProbeData *p) { return imagepipe_pnm_score(p, '1', '4'); }
static int pfm_probe(const AVProbeData *p) { return imagepipe_pnm_score(p, 'F', 'f'); }
static int phm_probe(const AVProbeData *p) { return imagepipe_pnm_score(p, 'H', 'h'); }
static int ppm_probe(const AVProbeData *p) { return imagepipe_pnm_score(p, '3', '6'); }
static int pam_probe(const AVProbeData *p) { return imagepipe_pnm_score(p, '7', '7'); }

static int imagepipe_gray_score(const AVProbeData *p, unsigned yuv)
{
    uint64_t score;
    const char *name = p->filename ? p->filename : "";
    return vive_imagepipe_gray(p->buf, (size_t)p->buf_size + AVPROBE_PADDING_SIZE,
                               (const uint8_t *)name, strlen(name), yuv, &score) ? score : 0;
}

static int pgm_probe(const AVProbeData *p) { return imagepipe_gray_score(p, 0); }
static int pgmyuv_probe(const AVProbeData *p) { return imagepipe_gray_score(p, 1); }
#endif
