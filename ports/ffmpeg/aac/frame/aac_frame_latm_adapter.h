/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_aac_frame_latm_mux(uint64_t handle, uint64_t *waiting)
{
    AACFrameReader *f = frame_reader(handle);
    struct LATMContext *latm = f->avctx->priv_data;
    int result;
#if CONFIG_LIBVIVE_AAC_CLASSIC
    /* The checked transport also owns its LOAS framing and starts at bit zero. */
    int length;
    skip_bits_long(&f->gb, -get_bits_count(&f->gb));
    result = latm_decode_transport(latm, f->packet, &f->gb, &length);
#else
    result = read_audio_mux_element(latm, &f->gb);
#endif
    *waiting = result > 0;
    return frame_result(f, result);
}

bool ff_aac_frame_latm_config(uint64_t handle, uint64_t *initialized, uint64_t *extradata)
{
    AACFrameReader *f = frame_reader(handle);
    struct LATMContext *latm = f->avctx->priv_data;
    *initialized = latm->initialized;
    *extradata = !!f->avctx->extradata;
    return true;
}

bool ff_aac_frame_latm_initialize(uint64_t handle)
{
    AACFrameReader *f = frame_reader(handle);
    struct LATMContext *latm = f->avctx->priv_data;
    int result = decode_audio_specific_config(f->ac, f->avctx, &f->ac->oc[1],
                                              f->avctx->extradata, f->avctx->extradata_size * 8LL, 1);
    if (result >= 0)
        latm->initialized = 1;
    return frame_result(f, result);
}

bool ff_aac_frame_clear_got(uint64_t handle)
{
    *frame_reader(handle)->got = 0;
    return true;
}

static int checked_latm_frame(AVCodecContext *avctx, AVFrame *out, int *got, AVPacket *packet)
{
    struct LATMContext *latm = avctx->priv_data;
    AACFrameReader f = { .ac = &latm->aac_ctx, .avctx = avctx, .frame = out,
                         .got = got, .packet = packet, .error = AVERROR_INVALIDDATA };
    uint64_t used;
    return vive_aac_frame_latm((uintptr_t)&f, packet->size, &used) ? (int)used : f.error;
}
