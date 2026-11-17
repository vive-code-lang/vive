/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_command_report.h"
#include "libavutil/intfloat.h"

typedef struct FFCommandReport {
    AVBPrint screen, script;
    int64_t *previous;
    int *first;
} FFCommandReport;

static inline FFCommandReport *ffpr(uint64_t job)
{
    return (FFCommandReport *)(uintptr_t)job;
}

bool ffpr_settings(uint64_t job, uint64_t *stats, uint64_t *progress,
                   uint64_t *first, uint64_t *previous, uint64_t *period)
{
    *stats = (int64_t)print_stats;
    *progress = !!progress_avio;
    *first = *ffpr(job)->first;
    *previous = *ffpr(job)->previous;
    *period = stats_period;
    return true;
}

bool ffpr_save_time(uint64_t job, uint64_t time)
{
    *ffpr(job)->previous = (int64_t)time;
    return true;
}

bool ffpr_output_ready(uint64_t *dumped, uint64_t *files)
{
    *dumped = atomic_load(&nb_output_dumped);
    *files = nb_output_files;
    return true;
}

bool ffpr_file_size(uint64_t *size)
{
    *size = of_filesize(output_files[0]);
    return true;
}

bool ffpr_begin(uint64_t job)
{
    av_bprint_init(&ffpr(job)->screen, 0, AV_BPRINT_SIZE_AUTOMATIC);
    av_bprint_init(&ffpr(job)->script, 0, AV_BPRINT_SIZE_AUTOMATIC);
    return true;
}

bool ffpr_next(uint64_t previous, uint64_t *stream)
{
    *stream = (uintptr_t)ost_iter((OutputStream *)(uintptr_t)previous);
    return true;
}

bool ffpr_kind(uint64_t stream, uint64_t *kind, uint64_t *encoded)
{
    OutputStream *ost = (OutputStream *)(uintptr_t)stream;
    *kind = (int64_t)ost->type;
    *encoded = !!ost->enc;
    return true;
}

bool ffpr_quality(uint64_t stream, uint64_t *quality, uint64_t *scale)
{
    *quality = (int64_t)atomic_load(&((OutputStream *)(uintptr_t)stream)->quality);
    *scale = FF_QP2LAMBDA;
    return true;
}

bool ffpr_video_counts(uint64_t stream, uint64_t *frames, uint64_t *filter)
{
    OutputStream *ost = (OutputStream *)(uintptr_t)stream;
    *frames = atomic_load(&ost->packets_written);
    *filter = (uintptr_t)ost->filter;
    return true;
}

bool ffpr_sync_counts(uint64_t filter, uint64_t *dups, uint64_t *drops)
{
    OutputFilter *out = (OutputFilter *)(uintptr_t)filter;
    *dups = atomic_load(&out->nb_frames_dup);
    *drops = atomic_load(&out->nb_frames_drop);
    return true;
}

bool ffpr_video(uint64_t job, uint64_t stream, uint64_t frames, uint64_t fps,
                uint64_t precision, uint64_t q)
{
    FFCommandReport *r = ffpr(job);
    OutputStream *ost = (OutputStream *)(uintptr_t)stream;
    av_bprintf(&r->screen, "frame=%5"PRId64" fps=%3.*f q=%3.1f ",
               (int64_t)frames, (int)precision, av_int2float((uint32_t)fps), av_int2float((uint32_t)q));
    av_bprintf(&r->script, "frame=%"PRId64"\n", (int64_t)frames);
    av_bprintf(&r->script, "fps=%.2f\n", av_int2float((uint32_t)fps));
    av_bprintf(&r->script, "stream_%d_%d_q=%.1f\n", ost->file->index, ost->index, av_int2float((uint32_t)q));
    return true;
}

bool ffpr_last_video(uint64_t job)
{
    av_bprintf(&ffpr(job)->screen, "L");
    return true;
}

bool ffpr_other_video(uint64_t job, uint64_t stream, uint64_t q)
{
    OutputStream *ost = (OutputStream *)(uintptr_t)stream;
    av_bprintf(&ffpr(job)->screen, "q=%2.1f ", av_int2float((uint32_t)q));
    av_bprintf(&ffpr(job)->script, "stream_%d_%d_q=%.1f\n",
               ost->file->index, ost->index, av_int2float((uint32_t)q));
    return true;
}

bool ffpr_copy_mode(uint64_t *enabled, uint64_t *start)
{
    *enabled = !!copy_ts;
    *start = copy_ts_first_pts;
    return true;
}

bool ffpr_save_copy_start(uint64_t start)
{
    copy_ts_first_pts = (int64_t)start;
    return true;
}

bool ffpr_put_size(uint64_t job, uint64_t known, uint64_t kib)
{
    if (known) av_bprintf(&ffpr(job)->screen, "size=%8.0fKiB time=", av_int2double(kib));
    else       av_bprintf(&ffpr(job)->screen, "size=N/A time=");
    return true;
}

bool ffpr_put_time(uint64_t job, uint64_t known, uint64_t negative, uint64_t hours,
                   uint64_t minutes, uint64_t seconds, uint64_t hundredths)
{
    if (known)
        av_bprintf(&ffpr(job)->screen, "%s%02"PRId64":%02d:%02d.%02d ",
                   negative ? "-" : "", (int64_t)hours, (int)minutes, (int)seconds, (int)hundredths);
    else
        av_bprintf(&ffpr(job)->screen, "N/A ");
    return true;
}

bool ffpr_bitrate(uint64_t job, uint64_t known, uint64_t rate)
{
    if (known) {
        av_bprintf(&ffpr(job)->screen, "bitrate=%6.1fkbits/s", av_int2double(rate));
        av_bprintf(&ffpr(job)->script, "bitrate=%6.1fkbits/s\n", av_int2double(rate));
    } else {
        av_bprintf(&ffpr(job)->screen, "bitrate=N/A");
        av_bprintf(&ffpr(job)->script, "bitrate=N/A\n");
    }
    return true;
}

bool ffpr_script_size(uint64_t job, uint64_t known, uint64_t size)
{
    if (known) av_bprintf(&ffpr(job)->script, "total_size=%"PRId64"\n", (int64_t)size);
    else       av_bprintf(&ffpr(job)->script, "total_size=N/A\n");
    return true;
}

bool ffpr_script_time(uint64_t job, uint64_t known, uint64_t pts, uint64_t negative,
                      uint64_t hours, uint64_t minutes, uint64_t seconds, uint64_t us)
{
    AVBPrint *script = &ffpr(job)->script;
    if (known) {
        av_bprintf(script, "out_time_us=%"PRId64"\n", (int64_t)pts);
        av_bprintf(script, "out_time_ms=%"PRId64"\n", (int64_t)pts);
        av_bprintf(script, "out_time=%s%02"PRId64":%02d:%02d.%06d\n",
                   negative ? "-" : "", (int64_t)hours, (int)minutes, (int)seconds, (int)us);
    } else {
        av_bprintf(script, "out_time_us=N/A\n");
        av_bprintf(script, "out_time_ms=N/A\n");
        av_bprintf(script, "out_time=N/A\n");
    }
    return true;
}

bool ffpr_counts(uint64_t job, uint64_t show, uint64_t dup, uint64_t dropped)
{
    FFCommandReport *r = ffpr(job);
    if (show)
        av_bprintf(&r->screen, " dup=%"PRId64" drop=%"PRId64, (int64_t)dup, (int64_t)dropped);
    av_bprintf(&r->script, "dup_frames=%"PRId64"\n", (int64_t)dup);
    av_bprintf(&r->script, "drop_frames=%"PRId64"\n", (int64_t)dropped);
    return true;
}

bool ffpr_speed(uint64_t job, uint64_t known, uint64_t speed)
{
    if (known) {
        av_bprintf(&ffpr(job)->screen, " speed=%4.3gx", av_int2double(speed));
        av_bprintf(&ffpr(job)->script, "speed=%4.3gx\n", av_int2double(speed));
    } else {
        av_bprintf(&ffpr(job)->screen, " speed=N/A");
        av_bprintf(&ffpr(job)->script, "speed=N/A\n");
    }
    return true;
}

bool ffpr_elapsed(uint64_t job, uint64_t h, uint64_t m, uint64_t s, uint64_t hundredths)
{
    av_bprintf(&ffpr(job)->screen, " elapsed=%"PRId64":%02d:%02d.%02d", (int64_t)h, (int)m, (int)s, (int)hundredths);
    return true;
}

bool ffpr_quiet_info(uint64_t *quiet)
{
    *quiet = AV_LOG_INFO > av_log_get_level();
    return true;
}

bool ffpr_publish(uint64_t job, uint64_t direct, uint64_t last)
{
    const char end = last ? '\n' : '\r';
    if (direct) fprintf(stderr, "%s    %c", ffpr(job)->screen.str, end);
    else        av_log(NULL, AV_LOG_INFO, "%s    %c", ffpr(job)->screen.str, end);
    fflush(stderr);
    return true;
}

bool ffpr_free_human(uint64_t job)
{
    av_bprint_finalize(&ffpr(job)->screen, NULL);
    return true;
}

bool ffpr_send_progress(uint64_t job, uint64_t last)
{
    AVBPrint *script = &ffpr(job)->script;
    av_bprintf(script, "progress=%s\n", last ? "end" : "continue");
    avio_write(progress_avio, (const unsigned char *)script->str, FFMIN(script->len, script->size - 1));
    avio_flush(progress_avio);
    av_bprint_finalize(script, NULL);
    return true;
}

bool ffpr_close_progress(uint64_t *status)
{
    *status = (int64_t)avio_closep(&progress_avio);
    return true;
}

bool ffpr_close_error(uint64_t status)
{
    av_log(NULL, AV_LOG_ERROR, "Error closing progress log, loss of information possible: %s\n", av_err2str((int)status));
    return true;
}

bool ffpr_finish(uint64_t job)
{
    *ffpr(job)->first = 0;
    return true;
}
