/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_H264_EXTRA_LOCAL
#include VIVE_H264_EXTRA_LOCAL
#else
#include <vive_h264_extra.h>
#endif

typedef struct AVCExtraArgs {
    const uint8_t *source;
    H264ParamSets *params;
    int *is_avc, *width;
    void *log;
    H2645Packet packet;
    uint8_t *scratch;
} AVCExtraArgs;

static inline AVCExtraArgs *vaxe_args(uint64_t ctx)
{
    return (AVCExtraArgs *)(uintptr_t)ctx;
}

bool vaxe_mode(uint64_t ctx, uint64_t mode)
{
    *vaxe_args(ctx)->is_avc = mode;
    return true;
}

bool vaxe_length_size(uint64_t ctx, uint64_t size)
{
    *vaxe_args(ctx)->width = size;
    return true;
}

bool vaxe_open(uint64_t ctx, uint64_t start, uint64_t stored, uint64_t size, uint64_t avc,
               uint64_t *result, uint64_t *count)
{
    AVCExtraArgs *a = vaxe_args(ctx);
    const uint8_t *raw = stored ? a->scratch : a->source;
    int flags = H2645_FLAG_SMALL_PADDING | (avc ? H2645_FLAG_IS_NALFF : 0);
    a->packet = (H2645Packet){0};
    *result = ff_h2645_packet_split(&a->packet, raw + start, size, a->log, 2, AV_CODEC_ID_H264, flags);
    *count = a->packet.nb_nals;
    return true;
}

bool vaxe_close(uint64_t ctx)
{
    ff_h2645_packet_uninit(&vaxe_args(ctx)->packet);
    return true;
}

bool vaxe_nal_kind(uint64_t ctx, uint64_t index, uint64_t *kind)
{
    *kind = vaxe_args(ctx)->packet.nals[index].type;
    return true;
}

bool vaxe_sps(uint64_t ctx, uint64_t index, uint64_t attempt, uint64_t *result)
{
    AVCExtraArgs *a = vaxe_args(ctx);
    H2645NAL *nal = &a->packet.nals[index];
    GetBitContext gb = nal->gb;
    if (attempt == 1)
        init_get_bits8(&gb, nal->raw_data + 1, nal->raw_size - 1);
    *result = ff_h264_decode_seq_parameter_set(attempt == 2 ? &nal->gb : &gb,
                                              a->log, a->params, attempt == 2);
    return true;
}

bool vaxe_pps(uint64_t ctx, uint64_t index, uint64_t *result)
{
    AVCExtraArgs *a = vaxe_args(ctx);
    H2645NAL *nal = &a->packet.nals[index];
    *result = ff_h264_decode_picture_parameter_set(&nal->gb, a->log, a->params, nal->size_bits);
    return true;
}

bool vaxe_report(uint64_t ctx, uint64_t message, uint64_t value)
{
    void *log = vaxe_args(ctx)->log;
    switch (message) {
    case 1: av_log(log, AV_LOG_DEBUG, "SPS decoding failure, trying again with the complete NAL\n"); break;
    case 2: av_log(log, AV_LOG_VERBOSE, "Ignoring NAL type %d in extradata\n", (int)value); break;
    case 3: av_log(log, AV_LOG_WARNING, "SPS decoding failure, trying again after escaping the NAL\n"); break;
    case 4: av_log(log, AV_LOG_ERROR, "avcC %d too short\n", (int)value); break;
    case 5: av_log(log, AV_LOG_ERROR, "Decoding sps %d from avcC failed\n", (int)value); break;
    case 6: av_log(log, AV_LOG_ERROR, "Decoding pps %d from avcC failed\n", (int)value); break;
    }
    return true;
}

bool vaxe_escaped_buffer(uint64_t ctx, uint64_t start, uint64_t size, uint64_t capacity,
                        uint64_t *length)
{
    AVCExtraArgs *a = vaxe_args(ctx);
    a->scratch = av_mallocz(capacity);
    if (!a->scratch)
        return false;
    if (!vive_avc_extra_escape(a->source + start, size, a->scratch, capacity, length)) {
        av_freep(&a->scratch);
        return false;
    }
    return true;
}

bool vaxe_release_buffer(uint64_t ctx)
{
    av_freep(&vaxe_args(ctx)->scratch);
    return true;
}

static int ff_vive_h264_extradata(const uint8_t *data, int size, H264ParamSets *ps,
                                  int *is_avc, int *width, int err, void *log)
{
    AVCExtraArgs args = { .source = data, .params = ps, .is_avc = is_avc, .width = width, .log = log };
    size_t span = data && size > 0 ? (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE : 0;
    uint64_t result;
    if (!vive_avc_extra((uintptr_t)&args, data, span, size, !!(err & AV_EF_EXPLODE),
                        AV_INPUT_BUFFER_PADDING_SIZE, AVERROR(EINVAL), AVERROR_INVALIDDATA,
                        AVERROR(ERANGE), AVERROR(ENOMEM), &result))
        return AVERROR_BUG;
    return (int)result;
}
