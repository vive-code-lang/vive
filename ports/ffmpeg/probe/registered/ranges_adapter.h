/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_probe_reserve_ranges(uint64_t count, uint64_t *status)
{
    ReadInterval *ranges = av_calloc(count, sizeof(*ranges));
    if (ranges) {
        av_freep(&read_intervals);
        read_intervals = ranges;
        read_intervals_nb = count;
    }
    *status = ranges ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}
bool ff_vive_probe_parse_range(uint64_t index, uint8_t *text, size_t n, uint64_t first, uint64_t *status)
{
    read_intervals[index].id = index;
    *status = (int64_t)parse_read_interval((const char *)text + first, &read_intervals[index]);
    return true;
}
bool ff_vive_probe_range_error(uint64_t index, uint8_t *text, size_t n, uint64_t first)
{
    av_log(NULL, AV_LOG_ERROR, "Error parsing read interval #%u '%s'\n", (unsigned)index, text + first);
    return true;
}
bool ff_vive_probe_report_range(uint64_t index)
{
    av_log(NULL, AV_LOG_VERBOSE, "Parsed log interval ");
    log_read_interval(&read_intervals[index], NULL, AV_LOG_VERBOSE);
    return true;
}
