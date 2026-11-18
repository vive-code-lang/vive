/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Borrow one FFmpeg encoder invocation. Surface sequences every element,
 * analysis, bit-reservoir iteration, and packet commit. */
typedef struct {
    AVCodecContext *avctx;
    AACEncContext *s;
    AVPacket *packet;
    const AVFrame *input;
    int *got;
    FFPsyWindowInfo windows[AAC_MAX_CHANNELS];
} AACEncodingFrame;

static AACEncodingFrame *encoding_frame(uint64_t ref) { return (void *)(uintptr_t)ref; }

static SingleChannelElement *frame_sce(AACEncodingFrame *f, uint64_t element, uint64_t lane)
{
    return &f->s->cpe[element].ch[lane];
}

bool ff_vive_aace_enqueue(uint64_t job, uint64_t *rc)
{
    AACEncodingFrame *f = encoding_frame(job);
    *rc = ff_af_queue_add(&f->s->afq, f->input);
    return true;
}

bool ff_vive_aace_frame_copy(uint64_t job)
{
    AACEncodingFrame *f = encoding_frame(job);
    copy_input_samples(f->s, f->input);
    return true;
}

bool ff_vive_aace_allocate(uint64_t job, uint64_t capacity, uint64_t *rc)
{
    AACEncodingFrame *f = encoding_frame(job);
    *rc = ff_alloc_packet(f->avctx, f->packet, capacity);
    return true;
}

bool ff_vive_aace_start_bits(uint64_t job)
{
    AACEncodingFrame *f = encoding_frame(job);
    init_put_bits(&f->s->pb, f->packet->data, f->packet->size);
    return true;
}

bool ff_vive_aace_ident(uint64_t job)
{
    AACEncodingFrame *f = encoding_frame(job);
    put_bitstream_info(f->s, LIBAVCODEC_IDENT);
    return true;
}

bool ff_vive_aace_tools(uint64_t job, uint64_t *pns, uint64_t *tns, uint64_t *intensity, uint64_t *mid, uint64_t *mark, uint64_t *find_tns, uint64_t *apply_tns, uint64_t *find_pns, uint64_t *find_is, uint64_t *find_ms)
{
    AACEncodingFrame *f = encoding_frame(job);
    AACEncContext *s = f->s;
    *pns = s->options.pns;
    *tns = s->options.tns;
    *intensity = s->options.intensity_stereo;
    *mid = (uint32_t)s->options.mid_side;
    *mark = !!s->coder->mark_pns;
    *find_tns = !!s->coder->search_for_tns;
    *apply_tns = !!s->coder->apply_tns_filt;
    *find_pns = !!s->coder->search_for_pns;
    *find_is = !!s->coder->search_for_is;
    *find_ms = !!s->coder->search_for_ms;
    return true;
}

bool ff_vive_aace_current(uint64_t job, uint64_t index)
{
    AACEncodingFrame *f = encoding_frame(job);
    f->s->cur_channel = index;
    return true;
}

bool ff_vive_aace_type(uint64_t job, uint64_t tag)
{
    AACEncodingFrame *f = encoding_frame(job);
    f->s->cur_type = tag;
    return true;
}

bool ff_vive_aace_rate_index(uint64_t job, uint64_t *index)
{
    AACEncodingFrame *f = encoding_frame(job);
    *index = f->s->samplerate_index;
    return true;
}

bool ff_vive_aace_lfe_window(uint64_t job, uint64_t index, uint64_t current, uint64_t previous, uint64_t shape, uint64_t windows, uint64_t group, uint64_t clip)
{
    AACEncodingFrame *f = encoding_frame(job);
    FFPsyWindowInfo *wi = &f->windows[index];
    wi->window_type[0] = current;
    wi->window_type[1] = previous;
    wi->window_shape = shape;
    wi->num_windows = windows;
    wi->grouping[0] = group;
    wi->clipping[0] = av_int2float(clip);
    return true;
}

bool ff_vive_aace_model_window(uint64_t job, uint64_t element, uint64_t lane, uint64_t index, uint64_t has_frame)
{
    AACEncodingFrame *f = encoding_frame(job);
    AACEncContext *s = f->s;
    IndividualChannelStream *ics = &frame_sce(f, element, lane)->ics;
    FFPsyWindowInfo *wi = &f->windows[index];
    float *samples = s->planar_samples[index] + 1024;
    *wi = s->psy.model->window(&s->psy, samples, has_frame ? samples + 512 : NULL,
                               index, ics->window_sequence[0]);
    return true;
}

bool ff_vive_aace_window_shape(uint64_t job, uint64_t index, uint64_t *sequence, uint64_t *shape, uint64_t *windows)
{
    AACEncodingFrame *f = encoding_frame(job);
    FFPsyWindowInfo *wi = &f->windows[index];
    *sequence = wi->window_type[0];
    *shape = wi->window_shape;
    *windows = wi->num_windows;
    return true;
}

bool ff_vive_aace_grouping(uint64_t job, uint64_t index, uint64_t w, uint64_t *groups)
{
    AACEncodingFrame *f = encoding_frame(job);
    FFPsyWindowInfo *wi = &f->windows[index];
    *groups = wi->grouping[w];
    return true;
}

bool ff_vive_aace_old_ics(uint64_t job, uint64_t element, uint64_t lane, uint64_t *sequence, uint64_t *shape, uint64_t *max_sfb)
{
    AACEncodingFrame *f = encoding_frame(job);
    IndividualChannelStream *ics = &frame_sce(f, element, lane)->ics;
    *sequence = ics->window_sequence[0];
    *shape = ics->use_kb_window[0];
    *max_sfb = ics->max_sfb;
    return true;
}

bool ff_vive_aace_num_bands(uint64_t job, uint64_t short_index, uint64_t *count)
{
    AACEncodingFrame *f = encoding_frame(job);
    *count = f->s->psy.num_bands[short_index];
    return true;
}

bool ff_vive_aace_set_ics(uint64_t job, uint64_t element, uint64_t lane, uint64_t old_seq, uint64_t old_shape, uint64_t sequence, uint64_t shape, uint64_t wins, uint64_t count, uint64_t max_sfb, uint64_t short_table, uint64_t short_width)
{
    AACEncodingFrame *f = encoding_frame(job);
    AACEncContext *s = f->s;
    IndividualChannelStream *ics = &frame_sce(f, element, lane)->ics;
    ics->window_sequence[1] = old_seq;
    ics->window_sequence[0] = sequence;
    ics->use_kb_window[1] = old_shape;
    ics->use_kb_window[0] = shape;
    ics->num_windows = wins;
    ics->num_swb = count;
    ics->max_sfb = max_sfb;
    ics->swb_sizes = s->psy.bands[short_width];
    ics->swb_offset = (short_table ? ff_swb_offset_128 : ff_swb_offset_1024)[s->samplerate_index];
    ics->tns_max_bands = (short_table ? ff_tns_max_bands_128 : ff_tns_max_bands_1024)[s->samplerate_index];
    return true;
}

bool ff_vive_aace_set_group(uint64_t job, uint64_t element, uint64_t lane, uint64_t window, uint64_t count)
{
    AACEncodingFrame *f = encoding_frame(job);
    IndividualChannelStream *ics = &frame_sce(f, element, lane)->ics;
    ics->group_len[window] = count;
    return true;
}

bool ff_vive_aace_clip(uint64_t job, uint64_t element, uint64_t lane, uint64_t index)
{
    AACEncodingFrame *f = encoding_frame(job);
    SingleChannelElement *sce = frame_sce(f, element, lane);
    aac_context_clipping(sce, &f->windows[index], f->s->planar_samples[index]);
    return true;
}

bool ff_vive_aace_frame_mdct(uint64_t job, uint64_t element, uint64_t lane, uint64_t index)
{
    AACEncodingFrame *f = encoding_frame(job);
    SingleChannelElement *sce = frame_sce(f, element, lane);
    apply_window_and_mdct(f->s, sce, f->s->planar_samples[index]);
    return true;
}

bool ff_vive_aace_range_ok(uint64_t job, uint64_t element, uint64_t lane, uint64_t *ok)
{
    AACEncodingFrame *f = encoding_frame(job);
    SingleChannelElement *sce = frame_sce(f, element, lane);
    *ok = vive_aace_spectral_range((const uint8_t *)sce->coeffs, sizeof(sce->coeffs), HAVE_BIGENDIAN);
    return true;
}

bool ff_vive_aace_input_error(uint64_t job)
{
    AACEncodingFrame *f = encoding_frame(job);
    av_log(f->avctx, AV_LOG_ERROR, "Input contains (near) NaN/+-Inf\n");
    return true;
}

bool ff_vive_aace_reduce_clip(uint64_t job, uint64_t element, uint64_t lane)
{
    AACEncodingFrame *f = encoding_frame(job);
    SingleChannelElement *sce = frame_sce(f, element, lane);
    avoid_clipping(f->s, sce);
    return true;
}

bool ff_vive_aace_set_common(uint64_t job, uint64_t element, uint64_t value)
{
    AACEncodingFrame *f = encoding_frame(job);
    ChannelElement *cpe = &f->s->cpe[element];
    cpe->common_window = value;
    return true;
}

bool ff_vive_aace_clear_is(uint64_t job, uint64_t element)
{
    AACEncodingFrame *f = encoding_frame(job);
    ChannelElement *cpe = &f->s->cpe[element];
    memset(cpe->is_mask, 0, sizeof(cpe->is_mask));
    return true;
}

bool ff_vive_aace_fill_ms(uint64_t job, uint64_t element, uint64_t byte)
{
    AACEncodingFrame *f = encoding_frame(job);
    ChannelElement *cpe = &f->s->cpe[element];
    memset(cpe->ms_mask, byte, sizeof(cpe->ms_mask));
    return true;
}

bool ff_vive_aace_frame_put(uint64_t job, uint64_t count, uint64_t value)
{
    AACEncodingFrame *f = encoding_frame(job);
    put_bits(&f->s->pb, count, value);
    return true;
}

bool ff_vive_aace_channel_reset(uint64_t job, uint64_t element, uint64_t lane)
{
    AACEncodingFrame *f = encoding_frame(job);
    SingleChannelElement *sce = frame_sce(f, element, lane);
    memset(&sce->tns, 0, sizeof(sce->tns));
    return true;
}

bool ff_vive_aace_reset_bands(uint64_t job, uint64_t element, uint64_t lane)
{
    SingleChannelElement *sce = frame_sce(encoding_frame(job), element, lane);
    return vive_aace_normalize_bands((uint8_t *)sce->band_type, sizeof(sce->band_type),
                                     sizeof(sce->band_type[0]), HAVE_BIGENDIAN);
}

bool ff_vive_aace_set_reservoir(uint64_t job, uint64_t allocation, uint64_t consumed)
{
    AACEncodingFrame *f = encoding_frame(job);
    f->s->psy.bitres.alloc = (int32_t)allocation;
    f->s->psy.bitres.bits = (int32_t)consumed;
    return true;
}

bool ff_vive_aace_previous_count(uint64_t job, uint64_t *bits)
{
    AACEncodingFrame *f = encoding_frame(job);
    *bits = f->s->last_frame_pb_count;
    return true;
}

bool ff_vive_aace_psych(uint64_t job, uint64_t element, uint64_t index, uint64_t count)
{
    AACEncodingFrame *f = encoding_frame(job);
    AACEncContext *s = f->s;
    ChannelElement *cpe = &f->s->cpe[element];
    const float *coeffs[] = { cpe->ch[0].coeffs, cpe->ch[1].coeffs };
    s->psy.model->analyze(&s->psy, index, coeffs, &f->windows[index]);
    return true;
}

bool ff_vive_aace_get_allocation(uint64_t job, uint64_t *allocation)
{
    AACEncodingFrame *f = encoding_frame(job);
    *allocation = (uint32_t)f->s->psy.bitres.alloc;
    return true;
}

bool ff_vive_aace_set_allocation(uint64_t job, uint64_t value)
{
    AACEncodingFrame *f = encoding_frame(job);
    f->s->psy.bitres.alloc = (int32_t)value;
    return true;
}

bool ff_vive_aace_mark_noise(uint64_t job, uint64_t element, uint64_t lane)
{
    AACEncodingFrame *f = encoding_frame(job);
    AACEncContext *s = f->s;
    SingleChannelElement *sce = frame_sce(f, element, lane);
    s->coder->mark_pns(s, f->avctx, sce);
    return true;
}

bool ff_vive_aace_quantize_frame(uint64_t job, uint64_t element, uint64_t lane)
{
    AACEncodingFrame *f = encoding_frame(job);
    AACEncContext *s = f->s;
    SingleChannelElement *sce = frame_sce(f, element, lane);
    s->coder->search_for_quantizers(f->avctx, s, sce, s->lambda);
    return true;
}

bool ff_vive_aace_search_tns(uint64_t job, uint64_t element, uint64_t lane)
{
    AACEncodingFrame *f = encoding_frame(job);
    AACEncContext *s = f->s;
    SingleChannelElement *sce = frame_sce(f, element, lane);
    s->coder->search_for_tns(s, sce);
    return true;
}

bool ff_vive_aace_filter_tns(uint64_t job, uint64_t element, uint64_t lane)
{
    AACEncodingFrame *f = encoding_frame(job);
    AACEncContext *s = f->s;
    SingleChannelElement *sce = frame_sce(f, element, lane);
    s->coder->apply_tns_filt(s, sce);
    return true;
}

bool ff_vive_aace_tns_flag(uint64_t job, uint64_t element, uint64_t lane, uint64_t *flag)
{
    AACEncodingFrame *f = encoding_frame(job);
    SingleChannelElement *sce = frame_sce(f, element, lane);
    *flag = sce->tns.present;
    return true;
}

bool ff_vive_aace_search_noise(uint64_t job, uint64_t element, uint64_t lane)
{
    AACEncodingFrame *f = encoding_frame(job);
    AACEncContext *s = f->s;
    SingleChannelElement *sce = frame_sce(f, element, lane);
    s->coder->search_for_pns(s, f->avctx, sce);
    return true;
}

bool ff_vive_aace_search_intensity(uint64_t job, uint64_t element)
{
    AACEncodingFrame *f = encoding_frame(job);
    AACEncContext *s = f->s;
    ChannelElement *cpe = &f->s->cpe[element];
    s->coder->search_for_is(s, f->avctx, cpe);
    return true;
}

bool ff_vive_aace_is_flag(uint64_t job, uint64_t element, uint64_t *value)
{
    AACEncodingFrame *f = encoding_frame(job);
    ChannelElement *cpe = &f->s->cpe[element];
    *value = cpe->is_mode;
    return true;
}

bool ff_vive_aace_use_intensity(uint64_t job, uint64_t element)
{
    AACEncodingFrame *f = encoding_frame(job);
    ChannelElement *cpe = &f->s->cpe[element];
    apply_intensity_stereo(cpe);
    return true;
}

bool ff_vive_aace_search_ms(uint64_t job, uint64_t element)
{
    AACEncodingFrame *f = encoding_frame(job);
    AACEncContext *s = f->s;
    ChannelElement *cpe = &f->s->cpe[element];
    s->coder->search_for_ms(s, cpe);
    return true;
}

bool ff_vive_aace_use_ms(uint64_t job, uint64_t element)
{
    AACEncodingFrame *f = encoding_frame(job);
    ChannelElement *cpe = &f->s->cpe[element];
    apply_mid_side_stereo(cpe);
    return true;
}

bool ff_vive_aace_adjust(uint64_t job, uint64_t element, uint64_t count)
{
    AACEncodingFrame *f = encoding_frame(job);
    ChannelElement *cpe = &f->s->cpe[element];
    adjust_frame_information(cpe, count);
    return true;
}

bool ff_vive_aace_write_ics(uint64_t job, uint64_t element)
{
    AACEncodingFrame *f = encoding_frame(job);
    ChannelElement *cpe = &f->s->cpe[element];
    put_ics_info(f->s, &cpe->ch[0].ics);
    return true;
}

bool ff_vive_aace_write_ms(uint64_t job, uint64_t element)
{
    AACEncodingFrame *f = encoding_frame(job);
    ChannelElement *cpe = &f->s->cpe[element];
    encode_ms_info(&f->s->pb, cpe);
    return true;
}

bool ff_vive_aace_ms_flag(uint64_t job, uint64_t element, uint64_t *value)
{
    AACEncodingFrame *f = encoding_frame(job);
    ChannelElement *cpe = &f->s->cpe[element];
    *value = cpe->ms_mode;
    return true;
}

bool ff_vive_aace_emit_channel(uint64_t job, uint64_t element, uint64_t lane, uint64_t common)
{
    AACEncodingFrame *f = encoding_frame(job);
    SingleChannelElement *sce = frame_sce(f, element, lane);
    encode_individual_channel(f->avctx, f->s, sce, common);
    return true;
}

bool ff_vive_aace_frame_bits(uint64_t job, uint64_t *count)
{
    AACEncodingFrame *f = encoding_frame(job);
    *count = put_bits_count(&f->s->pb);
    return true;
}

bool ff_vive_aace_get_lambda(uint64_t job, uint64_t *bits)
{
    AACEncodingFrame *f = encoding_frame(job);
    *bits = av_float2int(f->s->lambda);
    return true;
}

bool ff_vive_aace_set_lambda(uint64_t job, uint64_t bits)
{
    AACEncodingFrame *f = encoding_frame(job);
    f->s->lambda = av_int2float(bits);
    return true;
}

bool ff_vive_aace_restore(uint64_t job, uint64_t element, uint64_t lane)
{
    AACEncodingFrame *f = encoding_frame(job);
    SingleChannelElement *sce = frame_sce(f, element, lane);
    memcpy(sce->coeffs, sce->pcoeffs, sizeof(sce->coeffs));
    return true;
}

bool ff_vive_aace_flush_bits(uint64_t job)
{
    AACEncodingFrame *f = encoding_frame(job);
    flush_put_bits(&f->s->pb);
    return true;
}

bool ff_vive_aace_packet_count(uint64_t job, uint64_t *bytes, uint64_t *flags)
{
    AACEncodingFrame *f = encoding_frame(job);
    *bytes = put_bytes_output(&f->s->pb);
    *flags = (uint32_t)f->packet->flags;
    return true;
}

bool ff_vive_aace_commit_sizes(uint64_t job, uint64_t bits, uint64_t bytes)
{
    AACEncodingFrame *f = encoding_frame(job);
    f->s->last_frame_pb_count = bits;
    f->packet->size = bytes;
    return true;
}

bool ff_vive_aace_lambda_stats(uint64_t job, uint64_t *total, uint64_t *count)
{
    AACEncodingFrame *f = encoding_frame(job);
    *total = av_float2int(f->s->lambda_sum);
    *count = (uint32_t)f->s->lambda_count;
    return true;
}

bool ff_vive_aace_update_lambda_stats(uint64_t job, uint64_t total, uint64_t count)
{
    AACEncodingFrame *f = encoding_frame(job);
    f->s->lambda_sum = av_int2float(total);
    f->s->lambda_count = (int32_t)count;
    return true;
}

bool ff_vive_aace_copy_timestamps(uint64_t job)
{
    AACEncodingFrame *f = encoding_frame(job);
    ff_af_queue_remove(&f->s->afq, f->avctx->frame_size, &f->packet->pts, &f->packet->duration);
    return true;
}

bool ff_vive_aace_publish_packet(uint64_t job, uint64_t flags, uint64_t got)
{
    AACEncodingFrame *f = encoding_frame(job);
    f->packet->flags = (uint32_t)flags;
    *f->got = got;
    return true;
}

static int aac_encode_frame(AVCodecContext *avctx, AVPacket *packet, const AVFrame *input, int *got)
{
    AACEncContext *s = avctx->priv_data;
    AACEncodingFrame f = { .avctx = avctx, .s = s, .packet = packet, .input = input, .got = got };
    uint64_t status;
    av_assert0(vive_aace_frame((uintptr_t)&f, s->chan_map + 1, s->chan_map[0], s->channels, !!input,
                               s->afq.remaining_samples, s->afq.frame_alloc, s->afq.frame_count,
                               avctx->frame_num, avctx->bit_rate * 1024 / avctx->sample_rate,
                               !!(avctx->flags & AV_CODEC_FLAG_QSCALE), avctx->bit_rate_tolerance == 0,
                               avctx->global_quality, !!(avctx->flags & AV_CODEC_FLAG_BITEXACT), &status));
    return status;
}
