/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked input setup. */

bool vip_rate_file(uint64_t demux, uint64_t *copy, uint64_t *zero, uint64_t *effective, uint64_t *start, uint64_t *burst, uint64_t *wall_start, uint64_t *count)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    *copy = copy_ts;
    *zero = start_at_zero;
    *effective = d->f.start_time_effective;
    *start = d->f.start_time;
    *burst = (int64_t)(AV_TIME_BASE * d->readrate_initial_burst);
    *wall_start = d->wallclock_start;
    *count = d->f.nb_streams;
    return true;
}

bool vip_rate_stream(uint64_t demux, uint64_t index, uint64_t *stream, uint64_t *discard)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    DemuxStream *ds = ds_from_ist(d->f.streams[index]);
    *stream = (uintptr_t)ds;
    *discard = ds->discard;
    return true;
}

bool vip_rate_clock(uint64_t stream, uint64_t *first, uint64_t *pts, uint64_t *now, uint64_t *previous, uint64_t *resumed, uint64_t *resume_pts)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    *first = ds->first_dts;
    *pts = av_rescale(ds->dts, 1000000, AV_TIME_BASE);
    *now = av_gettime_relative();
    *previous = ds->lag;
    *resumed = ds->resume_wc;
    *resume_pts = ds->resume_pts;
    return true;
}

bool vip_rate_elapsed(uint64_t demux, uint64_t elapsed, uint64_t catchup, uint64_t *scaled)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    float rate = catchup ? d->readrate_catchup : d->readrate;
    *scaled = (int64_t)((int64_t)elapsed * rate);
    return true;
}

bool vip_rate_threshold(uint64_t lag, uint64_t previous, uint64_t *bits, uint64_t *threshold)
{
    double current = (int64_t)lag;
    double maximum = (int64_t)previous + 0.3 * AV_TIME_BASE;
    memcpy(bits, &current, sizeof(current));
    memcpy(threshold, &maximum, sizeof(maximum));
    return true;
}

bool vip_rate_save(uint64_t stream, uint64_t lag, uint64_t now, uint64_t pts)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    ds->lag = (int64_t)lag;
    ds->resume_wc = (int64_t)now;
    ds->resume_pts = (int64_t)pts;
    return true;
}

bool vip_rate_warn(uint64_t demux, uint64_t stream, uint64_t pts, uint64_t lag, uint64_t warned, uint64_t *next)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    int state = (int)warned;
    av_log_once(ds, AV_LOG_WARNING, AV_LOG_DEBUG, &state,
                "Resumed reading at pts %0.3f with rate %0.3f after a lag of %0.3fs\n",
                (float)(int64_t)pts/AV_TIME_BASE, d->readrate_catchup, (float)(int64_t)lag/AV_TIME_BASE);
    *next = state;
    return true;
}

bool vip_rate_clear(uint64_t stream)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    ds->lag = ds->resume_wc = ds->resume_pts = 0;
    return true;
}

bool vip_rate_sleep(uint64_t delay)
{
    av_usleep((unsigned)delay);
    return true;
}
