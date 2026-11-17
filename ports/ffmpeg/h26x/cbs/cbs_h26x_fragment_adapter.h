/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFViveCBSFragment {
    CodedBitstreamContext *ctx;
    CodedBitstreamFragment *frag;
    const H2645Packet *packet;
    uint8_t *data;
} FFViveCBSFragment;

static FFViveCBSFragment *vive_cbs_job(uint64_t h)
{
    return (FFViveCBSFragment *)(uintptr_t)h;
}

static unsigned vive_cbs_codec(enum AVCodecID codec)
{
    switch (codec) {
    case AV_CODEC_ID_H264: return 0;
    case AV_CODEC_ID_HEVC: return 1;
    case AV_CODEC_ID_VVC:  return 2;
    default:               return 3;
    }
}

int ff_cbs_h2645_unit_requires_zero_byte(enum AVCodecID codec, CodedBitstreamUnitType type, int index)
{
    uint64_t extra;
    vive_cbs_zero_byte(vive_cbs_codec(codec), type, index, &extra);
    return extra;
}

bool ff_vive_cbs_nal_trim(uint64_t h, uint64_t index, uint64_t *size)
{
    const H2645NAL *nal = &vive_cbs_job(h)->packet->nals[index];
    return vive_cbs_trim(nal->data, nal->size, size);
}

bool ff_vive_cbs_discard(uint64_t h)
{
    av_log(vive_cbs_job(h)->ctx->log_ctx, AV_LOG_VERBOSE, "Discarding empty 0 NAL unit\n");
    return true;
}

bool ff_vive_cbs_append(uint64_t h, uint64_t index, uint64_t size, uint64_t *status)
{
    FFViveCBSFragment *j = vive_cbs_job(h);
    const H2645NAL *nal = &j->packet->nals[index];
    AVBufferRef *ref = nal->raw_data == nal->data ? j->frag->data_ref : j->packet->rbsp.rbsp_buffer_ref;
    *status = ff_cbs_append_unit_data(j->frag, nal->type, (uint8_t *)nal->data, size, ref);
    return true;
}

int ff_cbs_h2645_fragment_add_nals(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag,
                                  const H2645Packet *packet)
{
    FFViveCBSFragment j = { ctx, frag, packet };
    uint64_t status;
    if (!vive_cbs_add_units((uintptr_t)&j, packet->nb_nals, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

bool ff_vive_cbs_unit_size(uint64_t h, uint64_t index, uint64_t *size)
{
    CodedBitstreamUnit *unit = &vive_cbs_job(h)->frag->units[index];
    av_assert0(unit->data);
    *size = unit->data_size;
    return true;
}

bool ff_vive_cbs_unit_info(uint64_t h, uint64_t index, uint64_t *kind, uint64_t *padding)
{
    CodedBitstreamUnit *unit = &vive_cbs_job(h)->frag->units[index];
    *kind = unit->type;
    *padding = unit->data_bit_padding;
    return true;
}

bool ff_vive_cbs_allocate(uint64_t h, uint64_t size)
{
    FFViveCBSFragment *j = vive_cbs_job(h);
    j->data = av_realloc(NULL, size);
    return j->data != NULL;
}

bool ff_vive_cbs_warn_padding(uint64_t h)
{
    av_log(vive_cbs_job(h)->ctx->log_ctx, AV_LOG_WARNING, "Probably invalid unaligned padding on non-final NAL unit.\n");
    return true;
}

bool ff_vive_cbs_set_padding(uint64_t h, uint64_t bits)
{
    vive_cbs_job(h)->frag->data_bit_padding = bits;
    return true;
}

bool ff_vive_cbs_write_unit(uint64_t h, uint64_t index, uint64_t at, uint64_t room,
                            uint64_t extra, uint64_t *written)
{
    FFViveCBSFragment *j = vive_cbs_job(h);
    CodedBitstreamUnit *unit = &j->frag->units[index];
    return vive_cbs_escape_unit(unit->data, unit->data_size, j->data + at, room, extra, written);
}

bool ff_vive_cbs_resize(uint64_t h, uint64_t size, uint64_t *status)
{
    *status = av_reallocp(&vive_cbs_job(h)->data, size);
    return true;
}

bool ff_vive_cbs_zero_padding(uint64_t h, uint64_t at, uint64_t size)
{
    memset(vive_cbs_job(h)->data + at, 0, size);
    return true;
}

bool ff_vive_cbs_create_ref(uint64_t h, uint64_t size)
{
    FFViveCBSFragment *j = vive_cbs_job(h);
    j->frag->data_ref = av_buffer_create(j->data, size, NULL, NULL, 0);
    return j->frag->data_ref != NULL;
}

bool ff_vive_cbs_release(uint64_t h)
{
    av_freep(&vive_cbs_job(h)->data);
    return true;
}

bool ff_vive_cbs_publish(uint64_t h, uint64_t size)
{
    FFViveCBSFragment *j = vive_cbs_job(h);
    j->frag->data = j->data;
    j->frag->data_size = size;
    return true;
}

int ff_cbs_h2645_assemble_fragment(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag)
{
    FFViveCBSFragment j = { ctx, frag };
    uint64_t status;
    if (!vive_cbs_assemble((uintptr_t)&j, frag->nb_units, vive_cbs_codec(ctx->codec->codec_id),
                           AV_INPUT_BUFFER_PADDING_SIZE, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
