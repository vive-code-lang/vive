/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WAV_PEAK_HOST_H
#define VIVE_WAV_PEAK_HOST_H
#include "peak_abi.h"

static inline AVFormatContext *wp_format(uint64_t ctx) { return (AVFormatContext *)(uintptr_t)ctx; }
static inline WAVMuxContext *wp_private(uint64_t ctx) { return wp_format(ctx)->priv_data; }
static inline WAVMuxContext *wp_state(uint64_t wav) { return (WAVMuxContext *)(uintptr_t)wav; }
static inline AVIOContext *wp_io(uint64_t io) { return (AVIOContext *)(uintptr_t)io; }
static int peak_write_frame(AVFormatContext *s);

bool ff_vive_wp_width(uint64_t ctx, uint64_t width)
{
    wp_private(ctx)->peak_bps = width;
    return true;
}

bool ff_vive_wp_increment(uint64_t ctx, uint64_t increment)
{
    wp_private(ctx)->size_increment = increment;
    return true;
}

bool ff_vive_wp_allocate(uint64_t ctx, uint64_t plane, uint64_t channels, uint64_t *success)
{
    WAVMuxContext *w = wp_private(ctx);
    int16_t **slot = plane ? &w->peak_maxneg : &w->peak_maxpos;
    *slot = av_calloc(channels, sizeof(**slot));
    *success = *slot != NULL;
    return true;
}

bool ff_vive_wp_release(uint64_t ctx, uint64_t plane)
{
    WAVMuxContext *w = wp_private(ctx);
    switch (plane) {
    case 0: av_freep(&w->peak_maxpos); break;
    case 1: av_freep(&w->peak_maxneg); break;
    default: av_freep(&w->peak_output); break;
    }
    return true;
}

bool ff_vive_wp_log(uint64_t ctx, uint64_t reason)
{
    AVFormatContext *s = wp_format(ctx);
    switch (reason) {
    case 0:
        av_log(s, AV_LOG_ERROR, "Codec %s not supported for Peak Chunk\n",
               avcodec_get_name(s->streams[0]->codecpar->codec_id));
        break;
    case 1: av_log(s, AV_LOG_ERROR, "Writing 16 bit peak for 8 bit audio does not make sense\n"); break;
    case 2: av_log(s, AV_LOG_ERROR, "Out of memory\n"); break;
    case 3: av_log(s, AV_LOG_INFO, "Writing local time and date to Peak Envelope Chunk\n"); break;
    default: av_log(s, AV_LOG_ERROR, "Failed to write timestamp\n"); break;
    }
    return true;
}

bool ff_vive_wp_disable(uint64_t ctx)
{
    wp_private(ctx)->write_peak = PEAK_OFF;
    return true;
}

bool ff_vive_wp_reserve(uint64_t ctx, uint64_t size, uint64_t *success)
{
    WAVMuxContext *w = wp_private(ctx);
    uint8_t *out = av_fast_realloc(w->peak_output, &w->peak_outbuf_size, size);
    *success = out != NULL;
    if (out)
        w->peak_output = out;
    return true;
}

bool ff_vive_wp_render(uint64_t ctx, uint64_t *written)
{
    WAVMuxContext *w = wp_private(ctx);
    int channels = wp_format(ctx)->streams[0]->codecpar->ch_layout.nb_channels;
    size_t size = (size_t)channels * sizeof(*w->peak_maxpos);
    return vive_wav_peak_emit((uint8_t *)w->peak_maxpos, size, (uint8_t *)w->peak_maxneg, size,
                              w->peak_output + w->peak_outbuf_bytes, w->peak_outbuf_size - w->peak_outbuf_bytes,
                              channels, w->peak_bps, w->peak_format, w->peak_ppv, HAVE_BIGENDIAN, written);
}

bool ff_vive_wp_publish(uint64_t ctx, uint64_t bytes, uint64_t frames)
{
    WAVMuxContext *w = wp_private(ctx);
    w->peak_outbuf_bytes = bytes;
    w->peak_num_frames = frames;
    return true;
}

bool ff_vive_wp_reduce(uint64_t ctx, const uint8_t *src, size_t length, uint64_t start,
                       uint64_t stop, uint64_t width, uint64_t channels, uint64_t limit)
{
    WAVMuxContext *w = wp_private(ctx);
    size_t size = channels * sizeof(*w->peak_maxpos);
    return vive_wav_peak_accumulate(src, length, (uint8_t *)w->peak_maxpos, size,
                                    (uint8_t *)w->peak_maxneg, size,
                                    start, stop, width, channels, limit, HAVE_BIGENDIAN);
}

bool ff_vive_wp_position(uint64_t ctx, uint64_t pos)
{
    wp_private(ctx)->peak_block_pos = pos;
    return true;
}

bool ff_vive_wp_finish(uint64_t ctx, uint64_t *status)
{
    *status = peak_write_frame(wp_format(ctx));
    return true;
}

bool ff_vive_wp_begin(uint64_t io, const uint8_t *tag, size_t length, uint64_t *bookmark)
{
    *bookmark = ff_start_tag(wp_io(io), (const char *)tag);
    return true;
}

bool ff_vive_wp_pending(uint64_t wav, uint64_t *count)
{
    *count = wp_state(wav)->peak_block_pos;
    return true;
}

bool ff_vive_wp_flags(uint64_t ctx, uint64_t *value)
{
    *value = wp_format(ctx)->flags;
    return true;
}

bool ff_vive_wp_clock(uint64_t *micros)
{
    *micros = av_gettime();
    return true;
}

bool ff_vive_wp_stamp(uint8_t *dst, size_t length, uint64_t secs, uint64_t millis, uint64_t *valid)
{
    struct tm local;
    time_t t = (int64_t)secs;
    *valid = strftime((char *)dst, length, "%Y:%m:%d:%H:%M:%S:", localtime_r(&t, &local)) != 0;
    if (*valid)
        av_strlcatf((char *)dst, length, "%03d", (int)(int64_t)millis);
    return true;
}

bool ff_vive_wp_peak_format(uint64_t wav, uint64_t *value)
{
    *value = wp_state(wav)->peak_format;
    return true;
}

bool ff_vive_wp_points_per_value(uint64_t wav, uint64_t *value)
{
    *value = wp_state(wav)->peak_ppv;
    return true;
}

bool ff_vive_wp_block_size(uint64_t wav, uint64_t *value)
{
    *value = wp_state(wav)->peak_block_size;
    return true;
}

bool ff_vive_wp_channel_count(uint64_t par, uint64_t *value)
{
    *value = ((AVCodecParameters *)(uintptr_t)par)->ch_layout.nb_channels;
    return true;
}

bool ff_vive_wp_frame_count(uint64_t wav, uint64_t *value)
{
    *value = wp_state(wav)->peak_num_frames;
    return true;
}

bool ff_vive_wp_word(uint64_t io, uint64_t value)
{
    avio_wl32(wp_io(io), value);
    return true;
}

bool ff_vive_wp_blob(uint64_t io, const uint8_t *data, size_t length)
{
    avio_write(wp_io(io), data, length);
    return true;
}

bool ff_vive_wp_zeros(uint64_t io, uint64_t size)
{
    ffio_fill(wp_io(io), 0, size);
    return true;
}

bool ff_vive_wp_envelope(uint64_t io, uint64_t wav)
{
    WAVMuxContext *w = wp_state(wav);
    avio_write(wp_io(io), w->peak_output, w->peak_outbuf_bytes);
    return true;
}

bool ff_vive_wp_end(uint64_t io, uint64_t bookmark)
{
    ff_end_tag(wp_io(io), (int64_t)bookmark);
    return true;
}

bool ff_vive_wp_data(uint64_t wav, uint64_t *current)
{
    *current = wp_state(wav)->data;
    return true;
}

bool ff_vive_wp_set_data(uint64_t wav, uint64_t start)
{
    wp_state(wav)->data = start;
    return true;
}

static av_cold void wav_deinit(AVFormatContext *s)
{
    vive_wav_peak_deinit((uintptr_t)s);
}

static av_cold int peak_init_writer(AVFormatContext *s)
{
    const WAVMuxContext *w = s->priv_data;
    const AVCodecParameters *par = s->streams[0]->codecpar;
    uint64_t result;
    return vive_wav_peak_init((uintptr_t)s, par->codec_id, w->peak_format, w->peak_ppv,
                              par->ch_layout.nb_channels, AVERROR(EINVAL), AVERROR(ERANGE),
                              AVERROR(ENOMEM), &result) ? (int)result : AVERROR_INVALIDDATA;
}

static int peak_write_frame(AVFormatContext *s)
{
    const WAVMuxContext *w = s->priv_data;
    uint64_t result;
    return vive_wav_peak_frame((uintptr_t)s, w->peak_outbuf_bytes, w->size_increment, w->peak_num_frames,
                               AVERROR(ERANGE), AVERROR(ENOMEM), &result)
           ? (int)result : AVERROR_INVALIDDATA;
}

static int peak_scan_packet(AVFormatContext *s, const AVPacket *pkt)
{
    const WAVMuxContext *w = s->priv_data;
    size_t capacity = FFMAX(pkt->size, 0);
    uint64_t result;
    if (pkt->buf) {
        uintptr_t offset = (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data;
        capacity = offset <= pkt->buf->size ? pkt->buf->size - offset : 0;
    }
    return vive_wav_peak_packet((uintptr_t)s, pkt->data, capacity, pkt->size, w->peak_bps,
                                s->streams[0]->codecpar->ch_layout.nb_channels,
                                w->peak_block_size, w->peak_block_pos, AVERROR_INVALIDDATA, &result)
           ? (int)result : AVERROR_INVALIDDATA;
}

static int peak_write_chunk(AVFormatContext *s)
{
    uint64_t result;
    uint8_t stamp[28];
    return vive_wav_peak_chunk((uintptr_t)s, (uintptr_t)s->priv_data, (uintptr_t)s->streams[0]->codecpar,
                               (uintptr_t)s->pb, stamp, sizeof(stamp), &result)
           ? (int)result : AVERROR_INVALIDDATA;
}
#endif
