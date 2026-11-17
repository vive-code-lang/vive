/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "host.h"

static ViveMpaEntropyHost *host(uint64_t job)
{
    return (ViveMpaEntropyHost *)(uintptr_t)job;
}

bool ff_vive_mpa_entropy_seek(uint64_t job, uint64_t pos, uint64_t *actual)
{
    *actual = host(job)->ops->seek(host(job), (int)pos);
    return true;
}

bool ff_vive_mpa_entropy_switch(uint64_t job, uint64_t pos, uint64_t end, uint64_t whole,
                                uint64_t *moved, uint64_t *limit, uint64_t *finish)
{
    int at = (int)pos, stop = (int)end, part = (int)whole;
    host(job)->ops->switch_reader(host(job), &at, &stop, &part);
    *moved = at;
    *limit = stop;
    *finish = part;
    return true;
}

bool ff_vive_mpa_entropy_overread(uint64_t job, uint64_t delta, uint64_t end, uint64_t whole)
{
    host(job)->ops->overread(host(job), (int)delta, (int)end, (int)whole);
    return true;
}

bool ff_vive_mpa_entropy_leftover(uint64_t job, uint64_t bits)
{
    host(job)->ops->leftover(host(job), (int)bits);
    return true;
}

bool ff_vive_mpa_entropy_trace(uint64_t job, uint64_t book, uint64_t region, uint64_t count,
                               uint64_t offset, uint64_t symbol)
{
    host(job)->ops->trace(host(job), book, region, count, offset, symbol);
    return true;
}

bool ff_vive_mpa_entropy_requant(uint64_t job, const uint8_t *quant, size_t len,
                                uint64_t pairs, uint64_t *status)
{
    *status = host(job)->ops->requant(host(job), quant, (int)pairs);
    return true;
}
