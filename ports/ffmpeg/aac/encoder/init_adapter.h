/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct { AVCodecContext *avctx; AACEncContext *s; } AACSetup;
static AACSetup *setup_job(uint64_t ref) { return (void *)(uintptr_t)ref; }

bool ff_vive_aacc_layout_match(uint64_t ref, uint64_t pce, uint64_t index, uint64_t *same)
{
    AACSetup *job = setup_job(ref);
    const AVChannelLayout *layout = pce ? &aac_pce_configs[index].layout : &aac_normal_chan_layouts[index];
    *same = !av_channel_layout_compare(&job->avctx->ch_layout, layout);
    return true;
}

bool ff_vive_aacc_layout_bind(uint64_t ref, uint64_t pce, uint64_t index)
{
    AACSetup *job = setup_job(ref);
    AACEncContext *s = job->s;
    s->needs_pce = pce;
    if (pce) {
        char buf[64];
        av_channel_layout_describe(&job->avctx->ch_layout, buf, sizeof(buf));
        av_log(job->avctx, AV_LOG_INFO, "Using a PCE to encode channel layout \"%s\"\n", buf);
        s->pce = aac_pce_configs[index];
        s->reorder_map = s->pce.reorder_map;
        s->chan_map = s->pce.config_map;
    } else {
        s->reorder_map = aac_chan_maps[s->channels - 1];
        s->chan_map = aac_chan_configs[s->channels - 1];
    }
    return true;
}

bool ff_vive_aacc_layout_reject(uint64_t ref)
{
    AACSetup *job = setup_job(ref);
    char buf[64];
    av_channel_layout_describe(&job->avctx->ch_layout, buf, sizeof(buf));
    av_log(job->avctx, AV_LOG_ERROR, "Unsupported channel layout \"%s\"\n", buf);
    return true;
}
bool ff_vive_aacc_elements(uint64_t ref, uint64_t *count)
{
    *count = setup_job(ref)->s->chan_map[0];
    return true;
}
bool ff_vive_aacc_tag(uint64_t ref, uint64_t index, uint64_t *tag)
{
    *tag = setup_job(ref)->s->chan_map[index + 1];
    return true;
}

bool ff_vive_aacc_init_config(uint64_t ref, uint64_t rate, uint64_t requested, uint64_t *ok)
{
    AACSetup *job = setup_job(ref);
    job->s->samplerate_index = rate;
    double bits = 1024.0 * (int64_t)requested / job->avctx->sample_rate;
    if (bits > 6144 * job->s->channels)
        av_log(job->avctx, AV_LOG_WARNING, "Too many bits %f > %d per frame requested, clamping to max\n",
               bits, 6144 * job->s->channels);
    job->avctx->bit_rate = FFMIN(6 * job->s->channels * job->avctx->sample_rate, (int64_t)requested);
    *ok = 1;
    return true;
}

bool ff_vive_aacc_profile_reject(uint64_t ref)
{
    av_log(setup_job(ref)->avctx, AV_LOG_ERROR, "Profile not supported!\n");
    return true;
}

bool ff_vive_aacc_init_modes(uint64_t ref, uint64_t profile, uint64_t mpeg2, uint64_t channels)
{
    AACSetup *job = setup_job(ref);
    AACEncContext *s = job->s;
    s->profile = job->avctx->profile = profile;
    if (mpeg2) {
        if (s->options.pns)
            av_log(job->avctx, AV_LOG_WARNING, "PNS unavailable in the \"mpeg2_aac_low\" profile, turning off\n");
        s->options.pns = 0;
    }
    s->coder = &ff_aac_coders[s->options.coder];
    if (channels > 3)
        s->options.mid_side = 0;
    ff_aac_float_common_init();
    return true;
}

bool ff_vive_aacc_dsp(uint64_t ref, uint64_t *rc)
{
    AACSetup *job = setup_job(ref);
    *rc = dsp_init(job->avctx, job->s);
    return true;
}

bool ff_vive_aacc_buffers(uint64_t ref, uint64_t *rc)
{
    AACSetup *job = setup_job(ref);
    *rc = alloc_buffers(job->avctx, job->s);
    return true;
}

bool ff_vive_aacc_extradata(uint64_t ref, uint64_t *rc)
{
    *rc = put_audio_specific_config(setup_job(ref)->avctx);
    return true;
}

bool ff_vive_aacc_psy(uint64_t ref, const uint8_t *grouping, size_t count, uint64_t *rc)
{
    AACSetup *job = setup_job(ref);
    AACEncContext *s = job->s;
    const int i = s->samplerate_index;
    const uint8_t *sizes[] = { ff_aac_swb_size_1024[i], ff_aac_swb_size_128[i] };
    int lengths[] = { ff_aac_num_swb_1024[i], ff_aac_num_swb_128[i] };
    *rc = ff_psy_init(&s->psy, job->avctx, 2, sizes, lengths, count, grouping);
    return true;
}

bool ff_vive_aacc_init_final(uint64_t ref, uint64_t seed)
{
    AACSetup *job = setup_job(ref);
    AACEncContext *s = job->s;
    ff_lpc_init(&s->lpc, 2 * job->avctx->frame_size, TNS_MAX_ORDER, FF_LPC_TYPE_LEVINSON);
    s->random_state = seed;
    ff_aacenc_dsp_init(&s->aacdsp);
    ff_af_queue_init(job->avctx, &s->afq);
    return true;
}

static av_cold int aac_encode_init(AVCodecContext *avctx)
{
    AACEncContext *s = avctx->priv_data;
    AACSetup job = { avctx, s };
    uint64_t status;
    uint8_t grouping[AAC_MAX_CHANNELS];
    s->last_frame_pb_count = 0;
    avctx->frame_size = avctx->initial_padding = 1024;
    s->lambda = avctx->global_quality > 0 ? avctx->global_quality : 120;
    s->channels = avctx->ch_layout.nb_channels;
    av_assert0(vive_aace_setup((uintptr_t)&job, s->channels, s->options.pce,
                               FF_ARRAY_ELEMS(aac_normal_chan_layouts), FF_ARRAY_ELEMS(aac_pce_configs),
                               avctx->sample_rate, avctx->bit_rate, avctx->profile,
                               grouping, sizeof(grouping), &status));
    return status == UINT64_MAX ? AVERROR(EINVAL) : (int)status;
}
