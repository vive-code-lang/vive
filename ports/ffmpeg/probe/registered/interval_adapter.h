/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFProbeIntervals { AVTextFormatContext *tfc; InputFile *file; } FFProbeIntervals;

bool ff_vive_probe_one_interval(uint64_t io, uint64_t id, uint64_t clock, uint64_t *next, uint64_t *status)
{
    FFProbeIntervals *s=(FFProbeIntervals *)(uintptr_t)io;
    const ReadInterval whole={0};
    int64_t stamp=(int64_t)clock;
    *status=(int64_t)read_interval_packets(s->tfc, s->file, id==UINT64_MAX ? &whole : &read_intervals[id], &stamp);
    *next=stamp;
    return true;
}

bool ff_vive_probe_parse_time(uint8_t *data, size_t n, uint64_t first, uint64_t *value, uint64_t *status)
{
    int64_t time=0;
    *status=(int64_t)av_parse_time(&time, (char *)data+first, 1);
    *value=time;
    return true;
}

bool ff_vive_probe_parse_integer(uint8_t *data, size_t n, uint64_t first, uint64_t *value, uint64_t *end)
{
    char *tail;
    *value=(uint64_t)strtoll((char *)data+first, &tail, 10);
    *end=tail-(char *)data;
    return true;
}
