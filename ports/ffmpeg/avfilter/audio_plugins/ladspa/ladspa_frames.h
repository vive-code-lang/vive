/* SPDX-License-Identifier: LGPL-2.1-or-later */
static AVFrame *lp_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vlad_frame_state(uint64_t h, uint64_t input, uint64_t *samples, uint64_t *writable,
                      uint64_t *inputs, uint64_t *outputs, uint64_t *handles, uint64_t *controls,
                      uint64_t *trim, uint64_t *pad, uint64_t *broken, uint64_t *latency)
{
    const LADSPAContext *s = lp_state(h);
    AVFrame *f = lp_frame(input);
    av_assert0(f->ch_layout.nb_channels == s->nb_inputs * s->nb_handles);
    *samples = f->nb_samples; *writable = av_frame_is_writable(f);
    *inputs = s->nb_inputs; *outputs = s->nb_outputs; *handles = s->nb_handles;
    *controls = s->nb_outputcontrols; *trim = s->in_trim; *pad = s->out_pad;
    *broken = !!(s->desc->Properties & LADSPA_PROPERTY_INPLACE_BROKEN); *latency = s->latency;
    return true;
}
bool vlad_frame(uint64_t h, uint64_t n, uint64_t *raw)
{
    *raw = (uintptr_t)ff_get_audio_buffer(lp_ctx(h)->outputs[0], n);
    return *raw != 0;
}
bool vlad_input_silence(uint64_t h, uint64_t n, uint64_t *raw)
{
    *raw = (uintptr_t)ff_get_audio_buffer(lp_ctx(h)->inputs[0], n);
    return *raw != 0;
}
bool vlad_free(uint64_t raw) { AVFrame *f = lp_frame(raw); av_frame_free(&f); return true; }
bool vlad_copy_props(uint64_t h, uint64_t in, uint64_t out)
{
    const LADSPAContext *s = lp_state(h);
    av_assert0(!s->nb_outputs || lp_frame(out)->ch_layout.nb_channels == s->nb_outputs * s->nb_handles);
    av_frame_copy_props(lp_frame(out), lp_frame(in));
    return true;
}
bool vlad_bind_audio(uint64_t h, uint64_t handle, uint64_t direction, uint64_t i,
                     uint64_t raw, uint64_t channel)
{
    LADSPAContext *s = lp_state(h);
    unsigned long port = (direction ? s->opmap : s->ipmap)[i];
    s->desc->connect_port(s->handles[handle], port, (LADSPA_Data *)lp_frame(raw)->extended_data[channel]);
    return true;
}
bool vlad_run(uint64_t h, uint64_t handle, uint64_t samples)
{
    LADSPAContext *s = lp_state(h);
    s->desc->run(s->handles[handle], samples);
    return true;
}
bool vlad_find_latency(uint64_t h, uint64_t *samples) { *samples = find_latency(lp_ctx(h), lp_state(h)); return true; }
bool vlad_set_latency(uint64_t h, uint64_t samples)
{
    LADSPAContext *s = lp_state(h);
    s->in_trim = s->out_pad = (int)samples;
    s->latency = 0;
    return true;
}
bool vlad_report_control(uint64_t h, uint64_t ctl, uint64_t source)
{
    LADSPAContext *s = lp_state(h);
    print_ctl_info(lp_ctx(h), source ? AV_LOG_INFO : AV_LOG_VERBOSE, s, ctl, s->ocmap, s->octlv, 1);
    return true;
}
bool vlad_remember(uint64_t h, uint64_t raw, uint64_t *status)
{
    const AVFrame *f = lp_frame(raw);
    const MetaItem meta = {f->pts, f->nb_samples};
    *status = av_fifo_write(lp_state(h)->fifo, &meta, 1);
    return true;
}
bool vlad_recall(uint64_t h, uint64_t *pts, uint64_t *count, uint64_t *status)
{
    MetaItem meta = {0};
    *status = av_fifo_read(lp_state(h)->fifo, &meta, 1);
    *pts = meta.pts; *count = meta.nb_samples;
    return true;
}
bool vlad_trim(uint64_t h, uint64_t *trim) { *trim = lp_state(h)->in_trim; return true; }
bool vlad_set_trim(uint64_t h, uint64_t trim) { lp_state(h)->in_trim = (int)trim; return true; }
bool vlad_output_info(uint64_t h, uint64_t raw, uint64_t *channels, uint64_t *pts, uint64_t *rate,
                      uint64_t *num, uint64_t *den, uint64_t *next_in, uint64_t *next_out)
{
    const AVFrame *f = lp_frame(raw);
    const LADSPAContext *s = lp_state(h);
    AVRational tb = lp_ctx(h)->inputs[0]->time_base;
    *channels = f->ch_layout.nb_channels; *pts = f->pts; *rate = f->sample_rate;
    *num = tb.num; *den = tb.den; *next_in = s->next_in_pts; *next_out = s->next_out_pts;
    return true;
}
bool vlad_shift(uint64_t raw, uint64_t ch, uint64_t offset, uint64_t kept)
{
    AVFrame *f = lp_frame(raw);
    return vive_ladspa_shift_plane(f->extended_data[ch], (size_t)f->nb_samples * sizeof(float), offset, kept);
}
bool vlad_size(uint64_t raw, uint64_t count) { lp_frame(raw)->nb_samples = count; return true; }
bool vlad_stamp(uint64_t h, uint64_t raw, uint64_t pts, uint64_t next_in, uint64_t next_out)
{
    LADSPAContext *s = lp_state(h);
    lp_frame(raw)->pts = (int64_t)pts; s->next_in_pts = (int64_t)next_in; s->next_out_pts = (int64_t)next_out;
    return true;
}
bool vlad_send(uint64_t h, uint64_t raw, uint64_t *status)
{ *status = ff_filter_frame(lp_ctx(h)->outputs[0], lp_frame(raw)); return true; }
bool vlad_ask(uint64_t h, uint64_t *status) { *status = ff_request_frame(lp_ctx(h)->inputs[0]); return true; }
bool vlad_request_state(uint64_t h, uint64_t *effect, uint64_t *rate, uint64_t *block, uint64_t *pts,
                        uint64_t *duration, uint64_t *pad, uint64_t *starting, uint64_t *outputs, uint64_t *controls)
{
    const LADSPAContext *s = lp_state(h);
    *effect = lp_ctx(h)->nb_inputs; *rate = s->sample_rate; *block = s->nb_samples;
    *pts = s->pts; *duration = s->duration; *pad = s->out_pad; *starting = s->next_in_pts;
    *outputs = s->nb_outputs; *controls = s->nb_outputcontrols;
    return true;
}
bool vlad_padding(uint64_t h, uint64_t raw, uint64_t count, uint64_t pts)
{
    AVFrame *f = lp_frame(raw);
    lp_state(h)->out_pad = (int)count - f->nb_samples; f->pts = (int64_t)pts;
    return true;
}
bool vlad_source_stamp(uint64_t h, uint64_t raw, uint64_t rate, uint64_t pts, uint64_t next)
{
    AVFrame *f = lp_frame(raw);
    f->sample_rate = rate; f->pts = (int64_t)pts; lp_state(h)->pts = (int64_t)next;
    return true;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    uint64_t status;
    return vive_ladspa_filter((uintptr_t)inlink->dst, (uintptr_t)in, AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}
static int request_frame(AVFilterLink *outlink)
{
    uint64_t status;
    return vive_ladspa_request((uintptr_t)outlink->src, AVERROR_EOF, AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}
