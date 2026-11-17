/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VEU_LOG_FMT "TARGET:%d LUFS    M:%6.1f S:%6.1f     I:%6.1f %s       LRA:%6.1f LU"

bool veu_set_meta(uint64_t raw, uint64_t kind, uint64_t index, uint64_t channel, uint64_t bits)
{
    static const char *const names[] = { "M", "S", "I", "LRA", "LRA.low", "LRA.high" };
    const char *type = index == 0 ? "sample" : "true";
    char key[64], value[128];
    if (kind == 0)
        snprintf(key,sizeof(key),"lavfi.r128.%s",names[index]);
    else if (kind == 1)
        snprintf(key,sizeof(key),"lavfi.r128.%s_peaks_ch%d",type,(int)channel);
    else
        snprintf(key,sizeof(key),"lavfi.r128.%s_peak",type);
    snprintf(value,sizeof(value),"%.3f",av_int2double(bits));
    av_dict_set(&veu_frame(raw)->metadata,key,value,0);
    return true;
}
bool veu_peak_value(uint64_t raw,uint64_t series,uint64_t ch,uint64_t *value)
{
    EBUR128Context *s = veu_state(raw);
    const double *planes[] = { s->sample_peaks, s->true_peaks_per_frame, s->true_peaks };
    *value = av_double2int(planes[series][ch]);
    return true;
}
bool veu_log_line(uint64_t raw,uint64_t pts,uint64_t m,uint64_t s,uint64_t i,uint64_t range,uint64_t relative)
{
    AVFilterContext *ctx=veu_ctx(raw);
    EBUR128Context *e=ctx->priv;
    av_log(ctx,e->loglevel,"t: %-10s " VEU_LOG_FMT,av_ts2timestr((int64_t)pts,&ctx->outputs[0]->time_base),
           e->target,av_int2double(m),av_int2double(s),av_int2double(i),relative ? "LU" : "LUFS",av_int2double(range));
    return true;
}
bool veu_peak_heading(uint64_t raw, uint64_t which)
{
    static const char *const series[] = { "SPK", "FTPK", "TPK" };
    av_log(veu_ctx(raw),veu_state(raw)->loglevel,"  %s:",series[which]);
    return true;
}
bool veu_log_decimal(uint64_t raw,uint64_t value)
{
    av_log(veu_ctx(raw),veu_state(raw)->loglevel," %5.1f",av_int2double(value));
    return true;
}
bool veu_peak_unit(uint64_t raw) { av_log(veu_ctx(raw),veu_state(raw)->loglevel," dBFS"); return true; }
bool veu_newline(uint64_t raw) { av_log(veu_ctx(raw),veu_state(raw)->loglevel,"\n"); return true; }
bool veu_summary_newline(uint64_t raw) { av_log(veu_ctx(raw),AV_LOG_INFO,"\n"); return true; }
bool veu_print_tick(uint64_t raw,uint64_t frame,uint64_t pts)
{
    EBUR128Context *s=veu_state(raw);
    return vive_ebu_report_tick(raw,frame,pts,s->meter_state,EBU_MEASURE_BYTES,s->metadata,s->loglevel!=AV_LOG_QUIET,
                                s->peak_mode,s->scale,s->target,s->nb_channels);
}
bool veu_log_summary(uint64_t raw,uint64_t i,uint64_t gate_i,uint64_t lra,uint64_t gate_lra,uint64_t low,uint64_t high)
{
    av_log(veu_ctx(raw),AV_LOG_INFO,"Summary:\n\n"
           "  Integrated loudness:\n    I:         %5.1f LUFS\n    Threshold: %5.1f LUFS\n\n"
           "  Loudness range:\n    LRA:       %5.1f LU\n    Threshold: %5.1f LUFS\n"
           "    LRA low:   %5.1f LUFS\n    LRA high:  %5.1f LUFS",
           av_int2double(i),av_int2double(gate_i),av_int2double(lra),av_int2double(gate_lra),
           av_int2double(low),av_int2double(high));
    return true;
}
bool veu_summary_peak(uint64_t raw,uint64_t series,uint64_t value)
{
    av_log(veu_ctx(raw),AV_LOG_INFO,"\n\n  %s peak:\n    Peak:      %5.1f dBFS",series ? "True" : "Sample",
           av_int2double(value));
    return true;
}
bool veu_summary(uint64_t raw)
{
    EBUR128Context *s=veu_state(raw);
    return vive_ebu_report_summary(raw,s->meter_state,EBU_MEASURE_BYTES,s->nb_channels==1 && s->dual_mono,
                                   av_double2int(s->pan_law),s->peak_mode,av_double2int(s->sample_peak),
                                   av_double2int(s->true_peak));
}
