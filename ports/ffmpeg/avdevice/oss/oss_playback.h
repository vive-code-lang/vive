/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_oss.h>
bool ff_vive_oss_output_connect(uint64_t j, uint64_t output, uint64_t *result)
{
    AVFormatContext *s = (void *)(uintptr_t)j;
    *result = ff_oss_audio_open(s, output, s->url);
    return true;
}
bool ff_vive_oss_output_disconnect(uint64_t j)
{
    AVFormatContext *s = (void *)(uintptr_t)j;
    ff_oss_audio_close(s->priv_data);
    return true;
}
static OSSAudioData *play_state(uint64_t j) { return ((AVFormatContext *)(uintptr_t)j)->priv_data; }
bool ff_vive_oss_stream_params(uint64_t j)
{
    AVFormatContext *s = (void *)(uintptr_t)j; OSSAudioData *dev = s->priv_data;
    dev->sample_rate = s->streams[0]->codecpar->sample_rate;
    dev->channels = s->streams[0]->codecpar->ch_layout.nb_channels;
    return true;
}
bool ff_vive_oss_length(uint64_t j, uint64_t *used) { *used = play_state(j)->buffer_ptr; return true; }
bool ff_vive_oss_set_length(uint64_t j, uint64_t used) { play_state(j)->buffer_ptr = used; return true; }
bool ff_vive_oss_store(uint64_t j, uint64_t offset, const uint8_t *data, size_t length)
{
    memcpy(play_state(j)->buffer + offset, data, length);
    return true;
}
bool ff_vive_oss_flush(uint64_t j, uint64_t offset, uint64_t size, uint64_t *status)
{
    OSSAudioData *s = play_state(j);
    ssize_t n = write(s->fd, s->buffer + offset, size);
    *status = n < 0 ? AVERROR(errno) : n;
    return true;
}
static int audio_write_header(AVFormatContext *s)
{
    uint64_t code;
    return vive_oss_output_open((uintptr_t)s, AVERROR(EIO), &code) ? (int)(int64_t)code : AVERROR_BUG;
}
static int audio_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    uint64_t code;
    return vive_oss_output_packet((uintptr_t)s, pkt->data, pkt->size, OSS_AUDIO_BLOCK_SIZE,
        AVERROR(EAGAIN), AVERROR(EINTR), AVERROR(EIO), &code) ? (int)(int64_t)code : AVERROR_BUG;
}
static int audio_write_trailer(AVFormatContext *s)
{
    uint64_t code;
    return vive_oss_output_close((uintptr_t)s, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
