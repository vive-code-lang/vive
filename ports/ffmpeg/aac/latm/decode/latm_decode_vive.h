/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The native AAC config decoder interprets MPEG-4 object types and channel
 * layouts. LATM owns its bit window, config changes and stored wire bytes. */
static int latm_read_asc(struct LATMContext *ctx, GetBitContext *gb, unsigned declared)
{
    AACDecContext *aac = &ctx->aac_ctx;
    AVCodecContext *avctx = aac->avctx;
    OutputConfiguration oc = { 0 };
    GetBitContext asc;
    uint64_t start = get_bits_count(gb), window, skip, bytes, replace, endpos;
    int end;

    if (!vive_latmd_asc_window(gb->size_in_bits, start, declared, &window))
        return AVERROR_INVALIDDATA;
    if (declared) {
        init_get_bits(&asc, gb->buffer, start + window);
        skip_bits_long(&asc, start);
    } else {
        asc = *gb;
    }

    end = decode_audio_specific_config_gb(NULL, avctx, &oc, &asc, start, !!declared);
    if (end < 0 || !vive_latmd_asc_update(start, end, window, ctx->initialized,
                           aac->oc[1].m4ac.sample_rate, oc.m4ac.sample_rate,
                           aac->oc[1].m4ac.chan_config, oc.m4ac.chan_config,
                           &skip, &bytes, &replace))
        return AVERROR_INVALIDDATA;

    if (replace) {
        if (ctx->initialized)
            av_log(avctx, AV_LOG_INFO, "audio config changed (sample_rate=%d, chan_config=%d)\n",
                   oc.m4ac.sample_rate, oc.m4ac.chan_config);
        else
            av_log(avctx, AV_LOG_DEBUG, "initializing latmctx\n");
        ctx->initialized = 0;
        if ((size_t)avctx->extradata_size < bytes) {
            av_free(avctx->extradata);
            avctx->extradata = av_malloc(bytes + AV_INPUT_BUFFER_PADDING_SIZE);
            if (!avctx->extradata)
                return AVERROR(ENOMEM);
        }
        avctx->extradata_size = bytes;
        if (!vive_latmd_copy_config(gb->buffer, gb->size_in_bits / 8, start,
                                    vive_latmd_limit(gb), avctx->extradata, bytes, &endpos))
            return AVERROR_INVALIDDATA;
        memset(avctx->extradata + bytes, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    }
    skip_bits_long(gb, skip);
    return 0;
}

static int latm_decode_transport(struct LATMContext *ctx,AVPacket *pkt,GetBitContext *gb,int *muxlength)
{
    AVCodecContext *avctx=ctx->aac_ctx.avctx;
    uint64_t action,pos,declared,version,version_a,size,reason,type,length,bits,remaining;
    uint64_t cap=vive_latmd_limit(gb);
    if (!vive_latmd_start(pkt->data,pkt->size,cap,ctx->audio_mux_version_A,!!avctx->extradata,
                          &action,&pos,&declared,&version,&version_a,&size))
        return AVERROR_INVALIDDATA;
    ctx->audio_mux_version_A=version_a;
    *muxlength=size;
    skip_bits_long(gb,pos);
    switch (action) {
    case 1: {
        int ret=latm_read_asc(ctx,gb,declared);
        if (ret<0) return ret;
        break;
    }
    case 2: av_log(avctx,AV_LOG_DEBUG,"no decoder config found\n");return 1;
    case 3: avpriv_request_sample(avctx,"Multiple programs");return AVERROR_PATCHWELCOME;
    case 4: avpriv_request_sample(avctx,"Multiple layers");return AVERROR_PATCHWELCOME;
    case 5: return AVERROR_INVALIDDATA;
    }
    if (!vive_latmd_tail(pkt->data,pkt->size,cap,get_bits_count(gb),action==1,version,version_a,
                         ctx->frame_length_type,ctx->frame_length,&reason,&pos,&type,&length,&bits,&remaining))
        return AVERROR_INVALIDDATA;
    ctx->frame_length_type=type;
    ctx->frame_length=length;
    skip_bits_long(gb,(int)pos-get_bits_count(gb));
    if (reason==2) av_log(avctx,AV_LOG_ERROR,"incomplete frame\n");
    if (reason==3) av_log(avctx,AV_LOG_ERROR,"frame length mismatch %d << %d\n",(int)bits,(int)remaining);
    return reason ? AVERROR_INVALIDDATA : 0;
}
