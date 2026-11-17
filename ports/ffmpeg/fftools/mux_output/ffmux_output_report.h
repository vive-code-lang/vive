/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_mux_output.h"

typedef struct FFMuxLatency {
    const FrameData *data;
    char *text;
    size_t capacity;
} FFMuxLatency;

static double ffout_real(uint64_t bits)
{
    double result;
    memcpy(&result, &bits, sizeof(result));
    return result;
}

bool ffout_now(uint64_t *now)
{
    *now = av_gettime_relative();
    return true;
}

bool ffout_clock_at(uint64_t job, uint64_t index, uint64_t *clock)
{
    const FFMuxLatency *latency = (FFMuxLatency *)(uintptr_t)job;
    *clock = latency->data->wallclock[index];
    return true;
}

bool ffout_latency_total(uint64_t job, uint64_t milliseconds)
{
    FFMuxLatency *latency = (FFMuxLatency *)(uintptr_t)job;
    snprintf(latency->text, latency->capacity, "total:%gms", ffout_real(milliseconds));
    return true;
}

bool ffout_latency_stage(uint64_t job, uint64_t from, uint64_t to,
                         uint64_t milliseconds, uint64_t percent)
{
    static const char *const names[] = { "demux", "decode", "filter", "encode", "mux" };
    FFMuxLatency *latency = (FFMuxLatency *)(uintptr_t)job;
    if (from == to)
        av_strlcatf(latency->text, latency->capacity, ", %s", names[from]);
    else
        av_strlcatf(latency->text, latency->capacity, ", %s-%s:", names[from], names[to]);
    av_strlcatf(latency->text, latency->capacity, " %gms/%d%%",
                ffout_real(milliseconds), (int)ffout_real(percent));
    return true;
}

static OutputFile *ffout_output(uint64_t mux)
{
    return &((Muxer *)(uintptr_t)mux)->of;
}

bool ffout_report_start(uint64_t mux)
{
    OutputFile *of = ffout_output(mux);
    av_log(of, AV_LOG_VERBOSE, "Output file #%d (%s):\n", of->index, of->url);
    return true;
}

bool ffout_stream_totals(uint64_t mux, uint64_t index, uint64_t *kind,
                         uint64_t *size, uint64_t *extra, uint64_t *packets, uint64_t *encoded)
{
    OutputStream *ost = ffout_output(mux)->streams[index];
    *kind = (int64_t)ost->st->codecpar->codec_type;
    *size = ms_from_ost(ost)->data_size_mux;
    *extra = (int64_t)ost->st->codecpar->extradata_size;
    *packets = atomic_load(&ost->packets_written);
    *encoded = !!ost->enc;
    return true;
}

bool ffout_report_stream(uint64_t mux, uint64_t index, uint64_t kind)
{
    OutputFile *of = ffout_output(mux);
    av_log(of, AV_LOG_VERBOSE, "  Output stream #%d:%d (%s): ",
           of->index, (int)index, av_get_media_type_string((int)kind));
    return true;
}

bool ffout_report_frames(uint64_t mux, uint64_t index)
{
    OutputFile *of = ffout_output(mux);
    av_log(of, AV_LOG_VERBOSE, "%"PRIu64" frames encoded", of->streams[index]->enc->frames_encoded);
    return true;
}

bool ffout_report_samples(uint64_t mux, uint64_t index)
{
    OutputFile *of = ffout_output(mux);
    av_log(of, AV_LOG_VERBOSE, " (%"PRIu64" samples)", of->streams[index]->enc->samples_encoded);
    return true;
}

bool ffout_report_separator(uint64_t mux)
{
    av_log(ffout_output(mux), AV_LOG_VERBOSE, "; ");
    return true;
}

bool ffout_report_packets(uint64_t mux, uint64_t packets, uint64_t size)
{
    OutputFile *of = ffout_output(mux);
    av_log(of, AV_LOG_VERBOSE, "%"PRIu64" packets muxed (%"PRIu64" bytes); ", packets, size);
    av_log(of, AV_LOG_VERBOSE, "\n");
    return true;
}

bool ffout_report_totals(uint64_t mux, uint64_t packets, uint64_t bytes)
{
    av_log(ffout_output(mux), AV_LOG_VERBOSE, "  Total: %"PRIu64" packets (%"PRIu64" bytes) muxed\n",
           packets, bytes);
    return true;
}

bool ffout_report_sizes(uint64_t mux, uint64_t video, uint64_t audio, uint64_t subs,
                        uint64_t other, uint64_t extra, uint64_t known, uint64_t overhead)
{
    char text[16] = "unknown";
    if (known)
        snprintf(text, sizeof(text), "%f%%", ffout_real(overhead));
    av_log(ffout_output(mux), AV_LOG_INFO,
           "video:%1.0fKiB audio:%1.0fKiB subtitle:%1.0fKiB other streams:%1.0fKiB "
           "global headers:%1.0fKiB muxing overhead: %s\n",
           ffout_real(video), ffout_real(audio), ffout_real(subs),
           ffout_real(other), ffout_real(extra), text);
    return true;
}
