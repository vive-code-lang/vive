/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg n8.1.1 GIF demuxer, copyright (c) 2012 Vitaliy E Sugrobov. */
#include <vive_gif_demux.h>

typedef struct GifInput {
    AVFormatContext *format;
    AVStream *stream;
    AVPacket *packet;
    AVBPrint comment;
    int result;
} GifInput;

static GifInput *gif_input(uint64_t job)
{
    return (GifInput *)(uintptr_t)job;
}
static AVIOContext *gif_io(uint64_t job)
{
    return gif_input(job)->format->pb;
}

bool ff_vive_gifd_read(uint64_t job, uint64_t count, uint64_t *value, uint64_t *got)
{
    AVIOContext *pb = gif_io(job);
    uint8_t bytes[8] = { 0 };
    if (count > sizeof(bytes))
        return false;
    if (count == 1 && pb->buf_ptr < pb->buf_end) {
        *value = *pb->buf_ptr++;
        *got = 1;
    } else {
        int read = avio_read(pb, bytes, count);
        *value = AV_RL64(bytes);
        *got = read > 0 ? read : 0;
    }
    return true;
}

bool ff_vive_gifd_app_id(uint64_t job, uint64_t *recognized, uint64_t *got)
{
    uint8_t identifier[sizeof(NETSCAPE_EXT_STR) - 1];
    int size = avio_read(gif_io(job), identifier, sizeof(identifier));
    *got = size > 0 ? size : 0;
    *recognized = vive_gif_demux_application_id(identifier, *got);
    return true;
}
bool ff_vive_gifd_block_window(uint64_t job, uint64_t *pending, uint64_t *ended)
{
    AVIOContext *pb = gif_io(job);
    uint64_t used;
    if (pb->buf_ptr == pb->buf_end) {
        /* avio_r8 also supplies the upstream zero terminator on EOF. */
        uint8_t length = avio_r8(pb);
        return vive_gif_demux_block_window(&length, 1, &used, pending, ended);
    }
    if (!vive_gif_demux_block_window(pb->buf_ptr, pb->buf_end - pb->buf_ptr,
                                     &used, pending, ended))
        return false;
    pb->buf_ptr += used;
    return true;
}
bool ff_vive_gifd_next(uint64_t job, uint64_t *value)
{
    AVIOContext *pb = gif_io(job);
    *value = avio_r8(pb);
    if (!avio_feof(pb))
        return true;
    gif_input(job)->result = AVERROR_EOF;
    return false;
}

bool ff_vive_gifd_seekback(uint64_t job, uint64_t count)
{
    int ret = ffio_ensure_seekback(gif_io(job), count);
    if (ret < 0) gif_input(job)->result = ret;
    return ret >= 0;
}
bool ff_vive_gifd_tell(uint64_t job, uint64_t *pos)
{
    *pos = avio_tell(gif_io(job));
    return true;
}
bool ff_vive_gifd_seek(uint64_t job, uint64_t pos)
{
    int64_t ret = avio_seek(gif_io(job), pos, SEEK_SET);
    if (ret < 0) gif_input(job)->result = ret;
    return ret >= 0;
}
bool ff_vive_gifd_skip(uint64_t job, uint64_t count, uint64_t *reached)
{
    *reached = avio_skip(gif_io(job), count) >= 0;
    return true;
}

bool ff_vive_gifd_stream(uint64_t job)
{
    GifInput *input = gif_input(job);
    GIFDemuxContext *g = input->format->priv_data;
    g->delay = g->default_delay;
    input->stream = avformat_new_stream(input->format, NULL);
    if (!input->stream) input->result = AVERROR(ENOMEM);
    return input->stream != NULL;
}
bool ff_vive_gifd_publish(uint64_t job, uint64_t width, uint64_t height,
                         uint64_t aspect, uint64_t frames, uint64_t duration,
                         uint64_t rate_num, uint64_t rate_den, uint64_t reduce)
{
    AVStream *st = gif_input(job)->stream;
    avpriv_set_pts_info(st, 64, 1, 100);
    ffstream(st)->need_parsing = AVSTREAM_PARSE_FULL_RAW;
    st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    st->codecpar->codec_id = AV_CODEC_ID_GIF;
    st->codecpar->width = width;
    st->codecpar->height = height;
    st->start_time = 0;
    st->duration = duration;
    st->nb_frames = frames;
    if (aspect) st->codecpar->sample_aspect_ratio = av_make_q(aspect, 64);
    if (reduce)
        av_reduce(&st->avg_frame_rate.num, &st->avg_frame_rate.den, rate_num, rate_den, INT_MAX);
    else if (rate_num)
        st->avg_frame_rate = (AVRational){ rate_num, rate_den };
    return true;
}
bool ff_vive_gifd_loop(uint64_t job, uint64_t raw, uint64_t iters)
{
    AVFormatContext *s = gif_input(job)->format;
    ((GIFDemuxContext *)s->priv_data)->total_iter = (int64_t)iters;
    av_log(s, AV_LOG_DEBUG, "Loop count is %d\n", (int)raw);
    return true;
}
bool ff_vive_gifd_comment_start(uint64_t job)
{
    av_bprint_init(&gif_input(job)->comment, 0, AV_BPRINT_SIZE_UNLIMITED);
    return true;
}
bool ff_vive_gifd_comment_read(uint64_t job, uint64_t count)
{
    avio_read_to_bprint(gif_io(job), &gif_input(job)->comment, count);
    return true;
}
bool ff_vive_gifd_comment_end(uint64_t job, uint64_t keep)
{
    GifInput *input = gif_input(job);
    if (keep) av_dict_set(&input->format->metadata, "comment", input->comment.str, 0);
    av_bprint_finalize(&input->comment, NULL);
    return true;
}
bool ff_vive_gifd_rewind(uint64_t job)
{
    return avio_seek(gif_io(job), 0, SEEK_SET) >= 0;
}
bool ff_vive_gifd_advance(uint64_t job, uint64_t iter)
{
    ((GIFDemuxContext *)gif_input(job)->format->priv_data)->iter_count = iter;
    return true;
}
bool ff_vive_gifd_allocate(uint64_t job, uint64_t capacity)
{
    GifInput *input = gif_input(job);
    input->result = av_new_packet(input->packet, capacity);
    return input->result >= 0;
}
bool ff_vive_gifd_fill(uint64_t job, uint64_t *size)
{
    GifInput *input = gif_input(job);
    AVPacket *packet = input->packet;
    packet->pos = avio_tell(gif_io(job));
    packet->stream_index = 0;
    input->result = avio_read_partial(gif_io(job), packet->data, packet->size);
    if (input->result < 0) return false;
    *size = input->result;
    return true;
}
bool ff_vive_gifd_shrink(uint64_t job, uint64_t size)
{
    av_shrink_packet(gif_input(job)->packet, size);
    return true;
}
bool ff_vive_gifd_release(uint64_t job)
{
    av_packet_unref(gif_input(job)->packet);
    return true;
}

static int gif_probe(const AVProbeData *p)
{
    return vive_gif_demux_probe(p->buf, p->buf_size) ? AVPROBE_SCORE_MAX : 0;
}
static int gif_read_header(AVFormatContext *s)
{
    const GIFDemuxContext *g = s->priv_data;
    GifInput input = { .format = s, .result = AVERROR_INVALIDDATA };
    return vive_gif_demux_header((uintptr_t)&input, !!(s->pb->seekable & AVIO_SEEKABLE_NORMAL),
                                 g->default_delay) ? 0 : input.result;
}
static int gif_read_packet(AVFormatContext *s, AVPacket *packet)
{
    const GIFDemuxContext *g = s->priv_data;
    GifInput input = { .format = s, .packet = packet, .result = AVERROR_INVALIDDATA };
    int seekable = !!(s->pb->seekable & AVIO_SEEKABLE_NORMAL);
    int ended = seekable && !g->ignore_loop && avio_feof(s->pb);
    vive_gif_demux_packet((uintptr_t)&input, seekable, g->ignore_loop, ended,
                          (int64_t)g->total_iter, g->iter_count);
    return input.result;
}
