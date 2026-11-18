/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_x265.h>
#include "libavutil/intfloat.h"

typedef struct FFViveX265Frame {
    AVCodecContext *av;
    libx265Context *ctx;
    AVPacket *packet;
    const AVFrame *frame;
    int *got;
    x265_picture input;
    x265_picture output[FF_X265_MAX_LAYERS];
    x265_nal *nals;
    uint32_t count;
} FFViveX265Frame;

static inline FFViveX265Frame *vx265_frame(uint64_t job)
{
    return (FFViveX265Frame *)(uintptr_t)job;
}

#include "x265_picture_adapter.h"

bool ff_vive_x265_frame_begin(uint64_t handle, uint64_t *ctx, uint64_t *input, uint64_t *copy,
                              uint64_t *invalid, uint64_t *nomem, uint64_t *invaliddata, uint64_t *external)
{
    FFViveX265Frame *j = vx265_frame(handle);
    j->ctx->api->picture_init(j->ctx->params, &j->input);
    j->input.userSEI.numPayloads = 0;
    *ctx = (uintptr_t)j->ctx;
    *input = j->frame != NULL;
    *copy = !!(j->av->flags & AV_CODEC_FLAG_COPY_OPAQUE);
    *invalid = (int64_t)AVERROR(EINVAL);
    *nomem = (int64_t)AVERROR(ENOMEM);
    *invaliddata = (int64_t)AVERROR_INVALIDDATA;
    *external = (int64_t)AVERROR_EXTERNAL;
    return true;
}
bool ff_vive_x265_encode(uint64_t handle, uint64_t present, uint64_t *status, uint64_t *count)
{
    FFViveX265Frame *j = vx265_frame(handle);
#if X265_BUILD >= 210 && X265_BUILD < 213
    x265_picture *layers[FF_X265_MAX_LAYERS];
    for (int i = 0; i < FF_ARRAY_ELEMS(layers); i++)
        layers[i] = &j->output[i];
    x265_picture **output = layers;
#else
    x265_picture *output = j->output;
#endif
    int rc = j->ctx->api->encoder_encode(j->ctx->encoder, &j->nals, &j->count,
                                        present ? &j->input : NULL, output);
    *status = (int64_t)rc;
    *count = j->count;
    return true;
}
bool ff_vive_x265_nal(uint64_t handle, uint64_t i, uint64_t *size, uint64_t *type)
{
    const x265_nal *nal = &vx265_frame(handle)->nals[i];
    *size = nal->sizeBytes;
    *type = nal->type;
    return true;
}
bool ff_vive_x265_packet_buffer(uint64_t handle, uint64_t size, uint64_t *status)
{
    FFViveX265Frame *j = vx265_frame(handle);
    *status = (int64_t)ff_get_encode_buffer(j->av, j->packet, (int)size, 0);
    return true;
}
bool ff_vive_x265_write_nal(uint64_t handle, uint64_t i, uint64_t at)
{
    FFViveX265Frame *j = vx265_frame(handle);
    const x265_nal *nal = &j->nals[i];
    return vive_x265_copy_nal(j->packet->data, j->packet->size, nal->payload, nal->sizeBytes, at);
}
bool ff_vive_x265_key(uint64_t handle)
{
    vx265_frame(handle)->packet->flags |= AV_PKT_FLAG_KEY;
    return true;
}
bool ff_vive_x265_output(uint64_t handle, uint64_t *pts, uint64_t *dts, uint64_t *slice, uint64_t *modern,
                         uint64_t *oldchar, uint64_t *qp, uint64_t *tag)
{
    const x265_picture *pic = vx265_frame(handle)->output;
    *pts = pic->pts;
    *dts = pic->dts;
    *slice = pic->sliceType;
    *modern = X265_BUILD >= 130;
#if X265_BUILD < 130
    *oldchar = pic->frameData.sliceType;
#else
    *oldchar = 0;
#endif
    *qp = av_double2int(pic->frameData.qp);
    *tag = (uintptr_t)pic->userData;
    return true;
}
bool ff_vive_x265_time(uint64_t handle, uint64_t pts, uint64_t dts)
{
    AVPacket *p = vx265_frame(handle)->packet;
    p->pts = (int64_t)pts;
    p->dts = (int64_t)dts;
    return true;
}
bool ff_vive_x265_disposable(uint64_t handle)
{
    vx265_frame(handle)->packet->flags |= AV_PKT_FLAG_DISPOSABLE;
    return true;
}
bool ff_vive_x265_stats(uint64_t handle, uint64_t quality, uint64_t type)
{
    ff_encode_add_stats_side_data(vx265_frame(handle)->packet, (int32_t)quality, NULL, 0, type);
    return true;
}
bool ff_vive_x265_duration(uint64_t handle, uint64_t i)
{
    FFViveX265Frame *j = vx265_frame(handle);
    j->packet->duration = j->ctx->rd[i].duration;
    return true;
}
bool ff_vive_x265_move_opaque(uint64_t handle, uint64_t i)
{
    FFViveX265Frame *j = vx265_frame(handle);
    ReorderedData *rd = &j->ctx->rd[i];
    j->packet->opaque = rd->frame_opaque;
    j->packet->opaque_ref = rd->frame_opaque_ref;
    rd->frame_opaque_ref = NULL;
    return true;
}
bool ff_vive_x265_got(uint64_t handle)
{
    *vx265_frame(handle)->got = 1;
    return true;
}
bool ff_vive_x265_output_error(uint64_t handle, uint64_t event)
{
    av_log(vx265_frame(handle)->av, AV_LOG_ERROR,
           event ? "Unknown picture type encountered.\n" : "Error getting output packet.\n");
    return true;
}
static int libx265_encode_frame(AVCodecContext *av, AVPacket *packet, const AVFrame *input, int *got)
{
    FFViveX265Frame job = { .av = av, .ctx = av->priv_data, .packet = packet, .frame = input, .got = got };
    uint64_t status;
    av_assert0(vive_x265_frame((uintptr_t)&job, &status));
    return (int32_t)status;
}
