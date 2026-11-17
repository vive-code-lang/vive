/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Shared AVIO and allocation ABI for the HEVC and VVC sample writers. */
bool FFMUX_HOST(normalize)(uint64_t j, uint64_t *status)
{
    FFMUX_CONTEXT *p = FFMUX_JOB(j);
    p->converted_size = p->size;
    *status = (uint32_t)ff_nal_parse_units_buf(p->input, &p->converted, &p->converted_size);
    p->data = p->converted;
    return true;
}

bool FFMUX_HOST(visit)(uint64_t j, uint64_t flags, uint64_t collect, uint64_t *status, uint64_t *count)
{
    FFMUX_CONTEXT *p = FFMUX_JOB(j);
    return FFMUX_SURFACE(units)(p->converted, p->converted_size, j, flags, collect, status, count);
}

bool FFMUX_HOST(release_input)(uint64_t j)
{
    av_freep(&FFMUX_JOB(j)->converted);
    return true;
}

bool FFMUX_HOST(passthrough)(uint64_t j, uint64_t *status)
{
    FFMUX_CONTEXT *p = FFMUX_JOB(j);
    *status = (uint32_t)ff_nal_parse_units(p->pb, p->input, p->size);
    return true;
}

bool FFMUX_HOST(write_unit)(uint64_t j, uint64_t at, uint64_t size)
{
    FFMUX_CONTEXT *p = FFMUX_JOB(j);
    avio_wb32(p->pb, size);
    avio_write(p->pb, p->data + at, size);
    return true;
}

int FFMUX_SAMPLE(AVIOContext *pb, const uint8_t *input, int size, int filter, int *ps_count)
{
    FFMUX_CONTEXT job = { .pb = pb, .input = input, .data = input, .size = size };
    uint64_t status, count;
    if (!FFMUX_SURFACE(sample)((uintptr_t)&job, !!filter, &status, &count))
        return AVERROR_INVALIDDATA;
    if (ps_count)
        *ps_count = count;
    return (int32_t)status;
}

typedef struct FFViveNALDynamic {
    const uint8_t *input;
    uint8_t **output;
    AVIOContext *pb;
    int *size, *count;
} FFViveNALDynamic;

bool FFMUX_HOST(dyn_open)(uint64_t j, uint64_t *status)
{
    FFViveNALDynamic *d = (void *)(uintptr_t)j;
    *status = (uint32_t)avio_open_dyn_buf(&d->pb);
    return true;
}

bool FFMUX_HOST(package)(uint64_t j, uint64_t filter, uint64_t *status)
{
    FFViveNALDynamic *d = (void *)(uintptr_t)j;
    *status = (uint32_t)FFMUX_SAMPLE(d->pb, d->input, *d->size, filter, d->count);
    return true;
}

bool FFMUX_HOST(dyn_abort)(uint64_t j)
{
    FFViveNALDynamic *d = (void *)(uintptr_t)j;
    ffio_free_dyn_buf(&d->pb);
    return true;
}

bool FFMUX_HOST(dyn_close)(uint64_t j)
{
    FFViveNALDynamic *d = (void *)(uintptr_t)j;
    *d->size = avio_close_dyn_buf(d->pb, d->output);
    return true;
}

int FFMUX_BUFFER(const uint8_t *input, uint8_t **output, int *size, int filter, int *count)
{
    FFViveNALDynamic d = { .input = input, .output = output, .size = size, .count = count };
    uint64_t status;
    return FFMUX_SURFACE(sample_buffer)((uintptr_t)&d, !!filter, &status) ? (int32_t)status : AVERROR_INVALIDDATA;
}

#undef FFMUX_HOST
#undef FFMUX_SURFACE
#undef FFMUX_CONTEXT
#undef FFMUX_JOB
#undef FFMUX_BUFFER
#undef FFMUX_SAMPLE
