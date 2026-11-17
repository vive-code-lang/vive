/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's EBU R128 analyzer keeps its own channel and integration state. */
#include "libavutil/intfloat.h"
#include "vive_loudnorm.h"

static AVFilterContext *vln_context(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static LoudNormContext *vln_state(uint64_t raw) { return vln_context(raw)->priv; }

bool vln_make_meter(uint64_t raw, uint64_t which, uint64_t channels, uint64_t rate)
{
    FFEBUR128State **meter = &vln_state(raw)->meter[which];
    if (*meter)
        ff_ebur128_destroy(meter);
    *meter = ff_ebur128_init(channels, rate, 0,
        FF_EBUR128_MODE_I | FF_EBUR128_MODE_S | FF_EBUR128_MODE_LRA | FF_EBUR128_MODE_SAMPLE_PEAK);
    return *meter != NULL;
}
bool vln_dual(uint64_t raw, uint64_t which)
{
    ff_ebur128_set_channel(vln_state(raw)->meter[which], 0, FF_EBUR128_DUAL_MONO);
    return true;
}
bool vln_measure(uint64_t raw, uint64_t which, uint64_t metric, uint64_t *bits)
{
    FFEBUR128State *meter = vln_state(raw)->meter[which];
    double value;
    switch (metric) {
    case 0: ff_ebur128_loudness_global(meter, &value); break;
    case 1: ff_ebur128_loudness_shortterm(meter, &value); break;
    case 2: ff_ebur128_loudness_range(meter, &value); break;
    default: ff_ebur128_relative_threshold(meter, &value); break;
    }
    *bits = av_double2int(value);
    return true;
}
bool vln_sample_peak(uint64_t raw, uint64_t which, uint64_t ch, uint64_t *bits)
{
    double value;
    ff_ebur128_sample_peak(vln_state(raw)->meter[which], ch, &value);
    *bits = av_double2int(value);
    return true;
}
bool vln_record_audio(uint64_t raw, uint64_t which, uint64_t key, uint64_t count)
{
    AVFrame *f = (AVFrame *)(uintptr_t)key;
    ff_ebur128_add_frames_double(vln_state(raw)->meter[which], (double *)f->data[0], count);
    return true;
}
bool vln_bad_report(uint64_t raw)
{
    av_log(vln_context(raw), AV_LOG_ERROR, "stats_file requested but print_format not specified\n");
    return true;
}
bool vln_open_stats(uint64_t raw, uint64_t *file)
{
    LoudNormContext *s = vln_state(raw);
    FILE *fp = NULL;
    if (s->stats_file_str) {
        if (!strcmp(s->stats_file_str, "-")) {
            fp = stdout;
        } else {
            fp = avpriv_fopen_utf8(s->stats_file_str, "w");
            if (!fp) {
                int err = AVERROR(errno);
                av_log(vln_context(raw), AV_LOG_ERROR, "Could not open stats file %s: %s\n",
                       s->stats_file_str, av_err2str(err));
                return false;
            }
        }
    }
    *file = (uintptr_t)fp;
    return true;
}
bool vln_close_stats(uint64_t raw)
{
    FILE *file = (FILE *)(uintptr_t)raw;
    if (file && file != stdout)
        fclose(file);
    return true;
}

bool vln_emit(uint64_t raw, uint64_t handle, uint64_t format, uint64_t linear,
              uint64_t ii, uint64_t ip, uint64_t il, uint64_t it,
              uint64_t oi, uint64_t op, uint64_t ol, uint64_t ot, uint64_t offset)
{
    FILE *file = (FILE *)(uintptr_t)handle;
    char stats[1024];
    const char *const pattern = format == JSON ?
        "{\n"
        "\t\"input_i\" : \"%.2f\",\n"
        "\t\"input_tp\" : \"%.2f\",\n"
        "\t\"input_lra\" : \"%.2f\",\n"
        "\t\"input_thresh\" : \"%.2f\",\n"
        "\t\"output_i\" : \"%.2f\",\n"
        "\t\"output_tp\" : \"%+.2f\",\n"
        "\t\"output_lra\" : \"%.2f\",\n"
        "\t\"output_thresh\" : \"%.2f\",\n"
        "\t\"normalization_type\" : \"%s\",\n"
        "\t\"target_offset\" : \"%.2f\"\n"
        "}\n" :
        "Input Integrated:   %+6.1f LUFS\n"
        "Input True Peak:    %+6.1f dBTP\n"
        "Input LRA:          %6.1f LU\n"
        "Input Threshold:    %+6.1f LUFS\n"
        "\n"
        "Output Integrated:  %+6.1f LUFS\n"
        "Output True Peak:   %+6.1f dBTP\n"
        "Output LRA:         %6.1f LU\n"
        "Output Threshold:   %+6.1f LUFS\n"
        "\n"
        "Normalization Type:   %s\n"
        "Target Offset:      %+6.1f LU\n";

    const char *mode = linear ? (format == JSON ? "linear" : "Linear")
                              : (format == JSON ? "dynamic" : "Dynamic");
    snprintf(stats, sizeof(stats), pattern,
             av_int2double(ii), av_int2double(ip), av_int2double(il), av_int2double(it),
             av_int2double(oi), av_int2double(op), av_int2double(ol), av_int2double(ot),
             mode, av_int2double(offset));
    av_log(vln_context(raw), AV_LOG_INFO, "\n%s", stats);
    if (file)
        fprintf(file, "%s", stats);
    return true;
}
