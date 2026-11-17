/* SPDX-License-Identifier: BSD-3-Clause. Copyright (C) 2010 Chris Moeller. See LICENSE.upstream. */

bool vhd_disable_conversion(uint64_t ctx)
{
    AVFilterContext *f = vhd_ctx(ctx);
    av_log(f, AV_LOG_VERBOSE, "Disabling automatic format conversion.\n");
    avfilter_graph_set_auto_convert(f->graph, AVFILTER_AUTO_CONVERT_NONE);
    return true;
}

bool vhd_config_before(uint64_t context, uint64_t requested, uint64_t actual, uint64_t rate)
{
    AVFilterContext *ctx = vhd_ctx(context);
    const char *fmt = av_get_sample_fmt_name(ctx->inputs[0]->format);
    if (requested != actual)
        av_log(ctx, AV_LOG_WARNING, "bits_per_sample %d does not fit into sample format %s, falling back to 16\n", (int)requested, fmt);
    else
        av_log(ctx, AV_LOG_VERBOSE, "Looking for %d-bit HDCD in sample format %s\n", (int)requested, fmt);
    if (actual != 16)
        av_log(ctx, AV_LOG_WARNING, "20 and 24-bit HDCD decoding is experimental\n");
    if (rate != 44100)
        av_log(ctx, AV_LOG_WARNING, "HDCD decoding for sample rates other than 44100 is experimental\n");
    return true;
}

bool vhd_config_after(uint64_t context, uint64_t cdt, uint64_t reset, uint64_t channels, uint64_t paired, uint64_t active)
{
    AVFilterContext *ctx = vhd_ctx(context);
    HDCDContext *s = ctx->priv;
    av_log(ctx, AV_LOG_VERBOSE, "CDT period: %dms (%u samples @44100Hz)\n", (int)cdt, (unsigned)reset);
    if (paired != active)
        av_log(ctx, AV_LOG_WARNING, "process_stereo disabled (channels = %d)\n", (int)channels);
    av_log(ctx, AV_LOG_VERBOSE, "Process mode: %s\n", active ? "process stereo channels together" : "process each channel separately");
    av_log(ctx, AV_LOG_VERBOSE, "Force PE: %s\n", s->force_pe ? "on" : "off");
    av_log(ctx, AV_LOG_VERBOSE, "Analyze mode: [%d] %s\n", s->analyze_mode, ana_mode_str[s->analyze_mode]);
    return true;
}

bool vhd_packet_error(uint64_t ctx, uint64_t kind, uint64_t bits, uint64_t counter)
{
    if (!kind)
        av_log(vhd_ctx(ctx), AV_LOG_VERBOSE, "hdcd error: Control A almost: 0x%02x near %d\n", (unsigned)bits & 255, (int)counter);
    else
        av_log(vhd_ctx(ctx), AV_LOG_VERBOSE, "hdcd error: Control B check failed: 0x%04x (0x%02x vs 0x%02x) near %d\n",
               (unsigned)bits & 65535, (unsigned)(bits >> 8) & 255, (unsigned)~bits & 255, (int)counter);
    return true;
}

bool vhd_mismatch(uint64_t ctx, uint64_t counter, uint64_t a, uint64_t b, uint64_t last)
{
    av_log(vhd_ctx(ctx), AV_LOG_VERBOSE, "hdcd error: Unmatched target_gain near %d: tg0: %0.1f, tg1: %0.1f, lvg: %0.1f\n",
           (int)counter, GAINTOFLOAT(a >> 7), GAINTOFLOAT(b >> 7), GAINTOFLOAT(last >> 7));
    return true;
}

bool vhd_channel_stats(uint64_t ctx, uint64_t ch, uint64_t a, uint64_t b, uint64_t c, uint64_t pe, uint64_t tf, uint64_t almost, uint64_t bad, uint64_t unmatched, uint64_t expired)
{
    av_log(vhd_ctx(ctx), AV_LOG_VERBOSE, "Channel %d: counter A: %d, B: %d, C: %d\n", (int)ch, (int)a, (int)b, (int)c);
    av_log(vhd_ctx(ctx), AV_LOG_VERBOSE, "Channel %d: pe: %d, tf: %d, almost_A: %d, checkfail_B: %d, unmatched_C: %d, cdt_expired: %d\n",
           (int)ch, (int)pe, (int)tf, (int)almost, (int)bad, (int)unmatched, (int)expired);
    return true;
}

bool vhd_gain_stat(uint64_t ctx, uint64_t ch, uint64_t level, uint64_t count)
{
    av_log(vhd_ctx(ctx), AV_LOG_VERBOSE, "Channel %d: tg %0.1f: %d\n", (int)ch, GAINTOFLOAT(level), (int)count);
    return true;
}

bool vhd_packet_stats(uint64_t ctx, uint64_t kind, uint64_t count)
{
    av_log(vhd_ctx(ctx), AV_LOG_VERBOSE, "Packets: type: %s, total: %d\n", pf_str[kind], (int)count);
    return true;
}

bool vhd_detection(uint64_t ctx, uint64_t found, uint64_t peak, uint64_t maxgain, uint64_t transient, uint64_t errors)
{
    if (found)
        av_log(vhd_ctx(ctx), AV_LOG_INFO, "HDCD detected: yes, peak_extend: %s, max_gain_adj: %0.1f dB, transient_filter: %s, detectable errors: %d%s\n",
               pe_str[peak], GAINTOFLOAT(maxgain), transient ? "detected" : "not detected", (int)errors, errors ? " (try -v verbose)" : "");
    else
        av_log(vhd_ctx(ctx), AV_LOG_INFO, "HDCD detected: no\n");
    return true;
}
