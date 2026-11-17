/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_oss.h>
bool ff_vive_oss_input_connect(uint64_t j, uint64_t output, uint64_t *result)
{
    AVFormatContext *s = (void *)(uintptr_t)j;
    *result = ff_oss_audio_open(s, output, s->url);
    return true;
}
bool ff_vive_oss_input_disconnect(uint64_t j)
{
    AVFormatContext *s = (void *)(uintptr_t)j;
    ff_oss_audio_close(s->priv_data);
    return true;
}
static OSSAudioData *capture_state(uint64_t j) { return ((AVFormatContext *)(uintptr_t)j)->priv_data; }
bool ff_vive_oss_new_stream(uint64_t j, uint64_t *stream)
{
    *stream = (uintptr_t)avformat_new_stream((void *)(uintptr_t)j, NULL);
    return true;
}
bool ff_vive_oss_describe(uint64_t j, uint64_t stream)
{
    OSSAudioData *s = capture_state(j); AVStream *st = (void *)(uintptr_t)stream;
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO; st->codecpar->codec_id = s->codec_id;
    st->codecpar->sample_rate = s->sample_rate; st->codecpar->ch_layout.nb_channels = s->channels;
    avpriv_set_pts_info(st, 64, 1, 1000000);
    return true;
}
bool ff_vive_oss_receive(uint64_t j, uint64_t p, uint64_t *ret)
{
    *ret = av_new_packet((void *)(uintptr_t)p, capture_state(j)->frame_size);
    return true;
}
bool ff_vive_oss_read(uint64_t j, uint64_t p, uint64_t *status)
{
    AVPacket *pkt = (void *)(uintptr_t)p;
    ssize_t n = read(capture_state(j)->fd, pkt->data, pkt->size);
    *status = n < 0 ? AVERROR(errno) : n;
    return true;
}
bool ff_vive_oss_discard(uint64_t p) { av_packet_unref((void *)(uintptr_t)p); return true; }
bool ff_vive_oss_bytes_used(uint64_t p, uint64_t size)
{
    ((AVPacket *)(uintptr_t)p)->size = size;
    return true;
}
bool ff_vive_oss_clock(uint64_t j, uint64_t *now, uint64_t *queued, uint64_t *rate, uint64_t *width,
                       uint64_t *channels, uint64_t *flip)
{
    OSSAudioData *s = capture_state(j); struct audio_buf_info info;
    *now = av_gettime(); *queued = ioctl(s->fd, SNDCTL_DSP_GETISPACE, &info) == 0 ? info.bytes : 0;
    *rate = s->sample_rate; *width = s->sample_size; *channels = s->channels; *flip = s->flip_left;
    return true;
}
bool ff_vive_oss_timestamp(uint64_t p, uint64_t pts) { ((AVPacket *)(uintptr_t)p)->pts = pts; return true; }
bool ff_vive_oss_invert(uint64_t p)
{
    AVPacket *pkt = (void *)(uintptr_t)p;
    return vive_oss_flip(pkt->data, pkt->size);
}
static int audio_read_header(AVFormatContext *s)
{
    uint64_t code;
    return vive_oss_input_open((uintptr_t)s, AVERROR(ENOMEM), AVERROR(EIO), &code) ? (int)(int64_t)code : AVERROR_BUG;
}
static int audio_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    uint64_t code;
    return vive_oss_input_packet((uintptr_t)s, (uintptr_t)pkt, AVERROR_EOF, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
static int audio_read_close(AVFormatContext *s)
{
    uint64_t code;
    return vive_oss_input_close((uintptr_t)s, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
