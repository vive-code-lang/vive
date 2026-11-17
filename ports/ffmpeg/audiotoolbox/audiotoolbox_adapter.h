/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AUDIOTOOLBOX_LOCAL
#include VIVE_AUDIOTOOLBOX_LOCAL
#else
#include <audiotoolbox_vive.h>
#endif

typedef struct ATDecodeContext {
    AVClass *av_class;
    AudioConverterRef converter;
    AudioStreamPacketDescription pkt_desc;
    AVPacket in_pkt, new_in_pkt;
    uint8_t *decoded_data;
    int channel_map[64];
    uint8_t *extradata;
    int extradata_size;
    int64_t last_pts;
    int eof;
} ATDecodeContext;

typedef struct ATStream {
    uint64_t format, bits, packet_bytes, fixed_frames, header, rate, channels;
} ATStream;

static int vive_at_stream_description(AVCodecContext *avctx, size_t packet, ATStream *s)
{
    ATDecodeContext *at = avctx->priv_data;
    return vive_at_format(avctx->codec_id, &s->format) &&
           vive_at_stream(s->format, at->extradata_size, avctx->bits_per_raw_sample,
                          avctx->block_align, packet, avctx->sample_rate, avctx->ch_layout.nb_channels,
                          &s->bits, &s->packet_bytes, &s->fixed_frames, &s->header,
                          &s->rate, &s->channels) ? 0 : AVERROR_INVALIDDATA;
}

static int vive_at_cookie(ATDecodeContext *at, const ATStream *s, int install,
                          AudioStreamBasicDescription *input, OSStatus *status)
{
    uint8_t *cookie = at->extradata;
    UInt32 size = at->extradata_size;
    if (s->header == 1) {
        size += 31;
        if (!(cookie = av_malloc(size))) return AVERROR(ENOMEM);
        if (!vive_at_aac_cookie(at->extradata, at->extradata_size, cookie, size)) {
            av_free(cookie);
            return AVERROR_INVALIDDATA;
        }
    }
    if (install)
        *status = AudioConverterSetProperty(at->converter, kAudioConverterDecompressionMagicCookie,
                                            size, cookie);
    else {
        UInt32 output_size = sizeof(*input);
        *status = AudioFormatGetProperty(kAudioFormatProperty_FormatInfo, size, cookie, &output_size, input);
    }
    if (cookie != at->extradata) av_free(cookie);
    return 0;
}

/* Core Audio can return a tagged layout, a bitmap or explicit descriptions. */
static AudioChannelLayout *vive_at_descriptions(AudioChannelLayout *layout, UInt32 *size)
{
    UInt32 tag = layout->mChannelLayoutTag;
    if (tag == kAudioChannelLayoutTag_UseChannelDescriptions) return layout;
    AudioFormatPropertyID prop = tag == kAudioChannelLayoutTag_UseChannelBitmap
                               ? kAudioFormatProperty_ChannelLayoutForBitmap : kAudioFormatProperty_ChannelLayoutForTag;
    UInt32 value = tag == kAudioChannelLayoutTag_UseChannelBitmap ? layout->mChannelBitmap : tag;
    AudioFormatGetPropertyInfo(prop, sizeof(value), &value, size);
    AudioChannelLayout *descriptions = av_malloc(*size);
    if (descriptions)
        AudioFormatGetProperty(prop, sizeof(value), &value, size, descriptions);
    av_free(layout);
    return descriptions;
}

static int vive_at_update(AVCodecContext *avctx)
{
    ATDecodeContext *at = avctx->priv_data;
    AudioStreamBasicDescription stream;
    UInt32 size = sizeof(stream);
    if (!AudioConverterGetProperty(at->converter, kAudioConverterCurrentInputStreamDescription, &size, &stream)) {
        if (stream.mSampleRate) avctx->sample_rate = stream.mSampleRate;
        av_channel_layout_uninit(&avctx->ch_layout);
        av_channel_layout_default(&avctx->ch_layout, stream.mChannelsPerFrame);
        avctx->frame_size = stream.mFramesPerPacket;
    }
    if (!AudioConverterGetProperty(at->converter, kAudioConverterCurrentOutputStreamDescription, &size, &stream)) {
        stream.mSampleRate = avctx->sample_rate;
        stream.mChannelsPerFrame = avctx->ch_layout.nb_channels;
        AudioConverterSetProperty(at->converter, kAudioConverterCurrentOutputStreamDescription, size, &stream);
    }
    if (!AudioConverterGetPropertyInfo(at->converter, kAudioConverterOutputChannelLayout, &size, NULL) && size) {
        AudioChannelLayout *layout = av_malloc(size);
        if (!layout) return AVERROR(ENOMEM);
        AudioConverterGetProperty(at->converter, kAudioConverterOutputChannelLayout, &size, layout);
        if (!(layout = vive_at_descriptions(layout, &size))) return AVERROR(ENOMEM);
        uint64_t mask;
        const size_t count = layout->mNumberChannelDescriptions;
        if (vive_at_layout((const uint8_t *)layout->mChannelDescriptions,
                           count * sizeof(AudioChannelDescription), (uint8_t *)at->channel_map, sizeof(at->channel_map),
                           count, sizeof(AudioChannelDescription), HAVE_BIGENDIAN, &mask)) {
            av_channel_layout_uninit(&avctx->ch_layout);
            av_channel_layout_from_mask(&avctx->ch_layout, mask);
        }
        av_free(layout);
    }
    if (!avctx->frame_size) avctx->frame_size = 2048;
    return 0;
}

static int vive_at_create(AVCodecContext *avctx, const AVPacket *pkt)
{
    ATDecodeContext *at = avctx->priv_data;
    ATStream s;
    OSStatus status;
    int ret = vive_at_stream_description(avctx, pkt ? pkt->size : 0, &s);
    if (ret < 0) return ret;
    avctx->sample_fmt = s.bits == 32 ? AV_SAMPLE_FMT_S32 : AV_SAMPLE_FMT_S16;
    AudioStreamBasicDescription input = { .mFormatID = s.format, .mBytesPerPacket = s.packet_bytes };
    if (s.header == 1 || s.header == 2) {
        if ((ret = vive_at_cookie(at, &s, 0, &input, &status)) < 0) return ret;
        if (status) {
            av_log(avctx, AV_LOG_ERROR, "AudioToolbox header-parse error: %i\n", (int)status);
            return AVERROR_UNKNOWN;
        }
#if CONFIG_MP1_AT_DECODER || CONFIG_MP2_AT_DECODER || CONFIG_MP3_AT_DECODER
    } else if (s.header == 3) {
        enum AVCodecID codec;
        int bitrate;
        if (ff_mpa_decode_header(AV_RB32(pkt->data), &avctx->sample_rate, &input.mChannelsPerFrame,
                                 &avctx->frame_size, &bitrate, &codec) < 0)
            return AVERROR_INVALIDDATA;
        input.mSampleRate = avctx->sample_rate;
        avctx->bit_rate = bitrate;
#endif
#if CONFIG_AC3_AT_DECODER || CONFIG_EAC3_AT_DECODER
    } else if (s.header == 4) {
        GetBitContext bits;
        AC3HeaderInfo hdr;
        init_get_bits8(&bits, pkt->data, pkt->size);
        if (ff_ac3_parse_header(&bits, &hdr) < 0) return AVERROR_INVALIDDATA;
        input.mSampleRate = hdr.sample_rate;
        input.mChannelsPerFrame = hdr.channels;
        avctx->frame_size = hdr.num_blocks * 256;
        avctx->bit_rate = hdr.bit_rate;
#endif
    } else {
        input.mSampleRate = s.rate;
        input.mChannelsPerFrame = s.channels;
    }
    avctx->sample_rate = input.mSampleRate;
    av_channel_layout_uninit(&avctx->ch_layout);
    avctx->ch_layout.order = AV_CHANNEL_ORDER_UNSPEC;
    avctx->ch_layout.nb_channels = input.mChannelsPerFrame;
    const UInt32 bytes = input.mChannelsPerFrame * (s.bits / 8);
    AudioStreamBasicDescription output = { .mSampleRate = input.mSampleRate, .mFormatID = kAudioFormatLinearPCM,
        .mFormatFlags = kAudioFormatFlagIsSignedInteger | kAudioFormatFlagIsPacked, .mFramesPerPacket = 1,
        .mBytesPerPacket = bytes, .mBytesPerFrame = bytes, .mChannelsPerFrame = input.mChannelsPerFrame,
        .mBitsPerChannel = s.bits };
    if (s.fixed_frames) input.mFramesPerPacket = s.fixed_frames;
    if ((status = AudioConverterNew(&input, &output, &at->converter))) {
        av_log(avctx, AV_LOG_ERROR, "AudioToolbox init error: %i\n", (int)status);
        return AVERROR_UNKNOWN;
    }
    if (s.header == 1 || s.header == 2) {
        if ((ret = vive_at_cookie(at, &s, 1, NULL, &status)) < 0) return ret;
        if (status) av_log(avctx, AV_LOG_WARNING, "AudioToolbox cookie error: %i\n", (int)status);
    }
    if (!vive_at_identity((uint8_t *)at->channel_map, sizeof(at->channel_map), HAVE_BIGENDIAN))
        return AVERROR_EXTERNAL;
    if ((ret = vive_at_update(avctx)) < 0) return ret;
    at->decoded_data = av_malloc_array(avctx->frame_size, (s.bits / 8) * avctx->ch_layout.nb_channels);
    if (!at->decoded_data) return AVERROR(ENOMEM);
    at->last_pts = AV_NOPTS_VALUE;
    return 0;
}

static int vive_at_extradata(ATDecodeContext *at, const uint8_t *data, size_t size)
{
    if (!size) return 0;
    at->extradata = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!at->extradata) return AVERROR(ENOMEM);
    memcpy(at->extradata, data, size);
    at->extradata_size = size;
    return 0;
}

static OSStatus vive_at_pull(AudioConverterRef converter, UInt32 *count, AudioBufferList *data,
                             AudioStreamPacketDescription **packets, void *opaque)
{
    ATDecodeContext *at = ((AVCodecContext *)opaque)->priv_data;
    uint64_t transfer, available, status, describe;
    if (!vive_at_pull_plan(at->eof, at->new_in_pkt.data != NULL, &transfer, &available, &status, &describe))
        return kAudio_ParamError;
    if (transfer) {
        av_packet_unref(&at->in_pkt);
        av_packet_move_ref(&at->in_pkt, &at->new_in_pkt);
    }
    *count = available;
    if (available) {
        data->mNumberBuffers = 1;
        data->mBuffers[0] = (AudioBuffer){0, at->in_pkt.size, at->in_pkt.data};
    }
    if (describe && packets) {
        *packets = &at->pkt_desc;
        at->pkt_desc.mDataByteSize = available ? at->in_pkt.size : 0;
    }
    return (OSStatus)status;
}

typedef struct ATJob {
    AVCodecContext *ctx;
    AVFrame *frame;
    int *got;
    AVPacket *packet;
} ATJob;

static inline ATJob *at_job(uint64_t job) { return (ATJob *)(uintptr_t)job; }
static inline ATDecodeContext *at_context(uint64_t job) { return at_job(job)->ctx->priv_data; }
static inline bool at_result(int ret, uint64_t *reason)
{
    if (ret >= 0) return true;
    *reason = ret;
    return false;
}

static inline bool ff_at_format_for(uint64_t job, uint64_t *out)
{
    *out = at_job(job)->ctx->codec_id;
    return true;
}

static inline bool ff_at_snapshot(uint64_t job, uint64_t *size, uint64_t *rate, uint64_t *channels)
{
    ATJob *j = at_job(job);
    *size = j->packet ? j->packet->size : 0;
    *rate = j->ctx->sample_rate;
    *channels = j->ctx->ch_layout.nb_channels;
    return true;
}

static inline bool ff_at_extra_size(uint64_t job, uint64_t *size)
{
    *size = at_context(job)->extradata_size;
    return true;
}

static inline bool ff_at_install_extra(uint64_t job, uint64_t source, uint64_t *reason)
{
    ATJob *j = at_job(job);
    size_t size = j->ctx->extradata_size;
    const uint8_t *data = j->ctx->extradata;
    if (source) data = av_packet_get_side_data(j->packet, AV_PKT_DATA_NEW_EXTRADATA, &size);
    return at_result(vive_at_extradata(at_context(job), data, size), reason);
}

static inline bool ff_at_converter(uint64_t job, uint64_t *exists)
{
    *exists = at_context(job)->converter != NULL;
    return true;
}

static inline bool ff_at_open_converter(uint64_t job, uint64_t *reason)
{
    ATJob *j = at_job(job);
    return at_result(vive_at_create(j->ctx, j->packet), reason);
}

static inline bool ff_at_queue_packet(uint64_t job, uint64_t empty, uint64_t *reason)
{
    ATDecodeContext *at = at_context(job);
    av_packet_unref(&at->new_in_pkt);
    if (empty) { at->eof = 1; return true; }
    return at_result(av_packet_ref(&at->new_in_pkt, at_job(job)->packet), reason);
}

static inline bool ff_at_fill_buffer(uint64_t job, uint64_t *status, uint64_t *samples,
                                     uint64_t *last, uint64_t *pts)
{
    ATJob *j = at_job(job);
    AVCodecContext *ctx = j->ctx;
    ATDecodeContext *at = ctx->priv_data;
    const size_t channels = ctx->ch_layout.nb_channels, width = av_get_bytes_per_sample(ctx->sample_fmt);
    UInt32 frames = ctx->frame_size;
    AudioBufferList output = { .mNumberBuffers = 1, .mBuffers = {
        { channels, width * frames * channels, at->decoded_data } } };
    j->frame->sample_rate = ctx->sample_rate;
    j->frame->flags |= AV_FRAME_FLAG_KEY;
    *status = (uint32_t)AudioConverterFillComplexBuffer(at->converter, vive_at_pull, ctx,
                                                        &frames, &output, NULL);
    j->frame->nb_samples = frames;
    *samples = frames;
    *last = at->last_pts;
    *pts = j->packet->pts;
    return true;
}

static inline bool ff_at_acquire_frame(uint64_t job, uint64_t *reason)
{
    ATJob *j = at_job(job);
    return at_result(ff_get_buffer(j->ctx, j->frame, 0), reason);
}

static inline bool ff_at_publish_frame(uint64_t job, uint64_t saved, uint64_t next, uint64_t *reason)
{
    ATJob *j = at_job(job);
    ATDecodeContext *at = at_context(job);
    const size_t channels = j->ctx->ch_layout.nb_channels;
    const size_t width = av_get_bytes_per_sample(j->ctx->sample_fmt);
    const size_t bytes = j->frame->nb_samples * channels * width;
    if (!vive_at_pcm(at->decoded_data, bytes, j->frame->data[0], bytes, (const uint8_t *)at->channel_map,
                     sizeof(at->channel_map), channels, j->frame->nb_samples, width, HAVE_BIGENDIAN))
        return at_result(AVERROR_INVALIDDATA, reason);
    if (saved) j->frame->pts = at->last_pts;
    at->last_pts = next;
    *j->got = 1;
    return true;
}

static inline bool ff_at_save_pts(uint64_t job, uint64_t next)
{
    at_context(job)->last_pts = next;
    return true;
}

static inline bool ff_at_warning(uint64_t job, uint64_t status)
{
    av_log(at_job(job)->ctx, AV_LOG_WARNING, "Decode error: %i\n", (int)status);
    return true;
}

static inline bool ff_at_reset(uint64_t job)
{
    AudioConverterReset(at_context(job)->converter);
    return true;
}

static inline bool ff_at_drop_packets(uint64_t job)
{
    ATDecodeContext *at = at_context(job);
    av_packet_unref(&at->new_in_pkt);
    av_packet_unref(&at->in_pkt);
    return true;
}

static inline bool ff_at_dispose(uint64_t job)
{
    ATDecodeContext *at = at_context(job);
    if (at->converter) AudioConverterDispose(at->converter);
    return true;
}

static inline bool ff_at_free_storage(uint64_t job)
{
    ATDecodeContext *at = at_context(job);
    av_freep(&at->decoded_data);
    av_freep(&at->extradata);
    return true;
}

#include <at_callbacks.h>

static int ffat_init_decoder(AVCodecContext *ctx)
{
    ATJob job = { .ctx = ctx };
    uint64_t result;
    return vive_at_initialize((uintptr_t)&job, &result) ? (int)result : AVERROR_EXTERNAL;
}

static int ffat_decode(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *pkt)
{
    ATJob job = { ctx, frame, got, pkt };
    uint64_t result;
    return vive_at_receive((uintptr_t)&job, &result) ? (int)result : AVERROR_EXTERNAL;
}

static void ffat_decode_flush(AVCodecContext *ctx)
{
    ATJob job = { .ctx = ctx };
    vive_at_reset_decoder((uintptr_t)&job);
}

static int ffat_close_decoder(AVCodecContext *ctx)
{
    ATJob job = { .ctx = ctx };
    return vive_at_close_decoder((uintptr_t)&job) ? 0 : AVERROR_EXTERNAL;
}
