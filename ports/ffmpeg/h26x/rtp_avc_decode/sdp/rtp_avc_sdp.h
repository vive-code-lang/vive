/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtp_avc_sdp.h>

typedef struct AVCSDPSetInput {
    AVFormatContext *format;
    const char *text;
    uint8_t **sets;
    int *size;
    uint8_t decoded[1024];
} AVCSDPSetInput;

typedef struct AVCSDPInput {
    AVFormatContext *format;
    AVStream *stream;
    PayloadContext *codec;
    const char *text;
} AVCSDPInput;

static inline AVCSDPInput *avc_sdp_input(uint64_t job)
{
    return (AVCSDPInput *)(uintptr_t)job;
}

bool ff_vive_ravcs_decode(uint64_t job, uint64_t offset, uint64_t size, uint64_t *count)
{
    AVCSDPSetInput *input = (void *)(uintptr_t)job;
    char text[1024];
    memcpy(text, input->text + offset, size);
    text[size] = 0;
    *count = (uint32_t)av_base64_decode(input->decoded, text, sizeof(input->decoded));
    return true;
}

bool ff_vive_ravcs_grow(uint64_t job, uint64_t previous, uint64_t size, uint64_t *status)
{
    AVCSDPSetInput *input = (void *)(uintptr_t)job;
    uint8_t *out = av_realloc(*input->sets, previous + size);
    if (!out) {
        av_log(input->format, AV_LOG_ERROR, "Unable to allocate memory for extradata!\n");
        *status = (uint32_t)AVERROR(ENOMEM);
    } else {
        *input->sets = out;
        *status = 0;
    }
    return true;
}

bool ff_vive_ravcs_store(uint64_t job, uint64_t previous, uint64_t size, uint64_t padding)
{
    AVCSDPSetInput *input = (void *)(uintptr_t)job;
    return vive_rtp_avc_append_set(input->decoded, size, *input->sets, previous + 4 + size + padding,
                                   previous, padding);
}

bool ff_vive_ravcs_size(uint64_t job, uint64_t size)
{
    AVCSDPSetInput *input = (void *)(uintptr_t)job;
    *input->size = size;
    return true;
}

int ff_h264_parse_sprop_parameter_sets(AVFormatContext *format, uint8_t **sets, int *size,
                                       const char *value)
{
    AVCSDPSetInput input = { .format = format, .text = value, .sets = sets, .size = size };
    uint64_t status;
    return vive_rtp_avc_sprop((const uint8_t *)value, strlen(value), (uintptr_t)&input, *size,
                              AV_INPUT_BUFFER_PADDING_SIZE, &status) ? (int32_t)status : AVERROR_BUG;
}

bool ff_vive_ravcs_mode(uint64_t job, uint64_t mode)
{
    AVCSDPInput *input = avc_sdp_input(job);
    av_log(input->format, AV_LOG_DEBUG, "RTP Packetization Mode: %d\n", (int32_t)mode);
    input->codec->packetization_mode = (int32_t)mode;
    return true;
}

bool ff_vive_ravcs_unsupported(uint64_t job)
{
    av_log(avc_sdp_input(job)->format, AV_LOG_ERROR, "Interleaved RTP mode is not supported yet.\n");
    return true;
}

bool ff_vive_ravcs_profile(uint64_t job, uint64_t id, uint64_t flags, uint64_t level)
{
    AVCSDPInput *input = avc_sdp_input(job);
    av_log(input->format, AV_LOG_DEBUG, "RTP Profile IDC: %x Profile IOP: %x Level: %x\n",
           (unsigned)id, (unsigned)flags, (unsigned)level);
    input->codec->profile_idc = id;
    input->codec->profile_iop = flags;
    input->codec->level_idc = level;
    return true;
}

bool ff_vive_ravcs_missing(uint64_t job)
{
    av_log(avc_sdp_input(job)->format, AV_LOG_WARNING, "Missing PPS in sprop-parameter-sets, ignoring\n");
    return true;
}

bool ff_vive_ravcs_reset(uint64_t job)
{
    AVCodecParameters *par = avc_sdp_input(job)->stream->codecpar;
    par->extradata_size = 0;
    av_freep(&par->extradata);
    return true;
}

bool ff_vive_ravcs_sets(uint64_t job, uint64_t *status)
{
    AVCSDPInput *input = avc_sdp_input(job);
    AVCodecParameters *par = input->stream->codecpar;
    *status = (uint32_t)ff_h264_parse_sprop_parameter_sets(input->format, &par->extradata,
                                                          &par->extradata_size, input->text);
    return true;
}

bool ff_vive_ravcs_describe_sets(uint64_t job)
{
    AVCSDPInput *input = avc_sdp_input(job);
    AVCodecParameters *par = input->stream->codecpar;
    av_log(input->format, AV_LOG_DEBUG, "Extradata set to %p (size: %d)\n", par->extradata, par->extradata_size);
    return true;
}

static int sdp_parse_fmtp_config_h264(AVFormatContext *format, AVStream *stream,
                                       PayloadContext *codec, const char *attr, const char *value)
{
    AVCSDPInput input = { format, stream, codec, value };
    uint64_t status;
    return vive_rtp_avc_fmtp((const uint8_t *)attr, strlen(attr), (const uint8_t *)value, strlen(value),
                             (uintptr_t)&input, &status) ? (int32_t)status : AVERROR_BUG;
}

bool ff_vive_ravcs_trailing_height(uint64_t job, uint64_t at, uint64_t *height)
{
    /* A missing dash leaves the original helper looking one byte beyond the
     * first C string. Only its caller knows what follows that terminator. */
    *height = (uint32_t)atoi((const char *)(uintptr_t)job + at);
    return true;
}

void ff_h264_parse_framesize(AVCodecParameters *par, const char *text)
{
    uint64_t width, height;
    if (vive_rtp_avc_framesize((const uint8_t *)text, strlen(text), (uintptr_t)text, &width, &height)) {
        par->width = (int32_t)width;
        par->height = (int32_t)height;
    }
}

bool ff_vive_ravcs_line_size(uint64_t job, uint64_t offset)
{
    AVCSDPInput *input = avc_sdp_input(job);
    ff_h264_parse_framesize(input->stream->codecpar, input->text + offset);
    return true;
}

bool ff_vive_ravcs_line_fields(uint64_t job, uint64_t offset, uint64_t *status)
{
    AVCSDPInput *input = avc_sdp_input(job);
    *status = (uint32_t)ff_parse_fmtp(input->format, input->stream, input->codec,
                                     input->text + offset, sdp_parse_fmtp_config_h264);
    return true;
}

static int parse_h264_sdp_line(AVFormatContext *format, int index, PayloadContext *codec, const char *text)
{
    AVCSDPInput input = { format, index < 0 ? NULL : format->streams[index], codec, text };
    uint64_t status;
    return vive_rtp_avc_sdp_line((const uint8_t *)text, index < 0 ? 0 : strlen(text), (uintptr_t)&input,
                                 (uint32_t)index, &status) ? (int32_t)status : AVERROR_BUG;
}

bool ff_vive_ravcs_counter(uint64_t job, uint64_t index, uint64_t *count)
{
#ifdef DEBUG
    const PayloadContext *codec = (void *)(uintptr_t)job;
    *count = (uint32_t)codec->packet_types_received[index];
#else
    *count = 0;
#endif
    return true;
}

bool ff_vive_ravcs_describe_count(uint64_t index, uint64_t count)
{
    av_log(NULL, AV_LOG_DEBUG, "Received %d packets of type %d\n", (int32_t)count, (int)index);
    return true;
}

static void h264_close_context(PayloadContext *codec)
{
#ifdef DEBUG
    vive_rtp_avc_sdp_close((uintptr_t)codec, FF_ARRAY_ELEMS(codec->packet_types_received));
#else
    vive_rtp_avc_sdp_close((uintptr_t)codec, 0);
#endif
}
