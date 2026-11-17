/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "host.h"

static ViveMpaHistoryHost *host(uint64_t raw)
{
    return (ViveMpaHistoryHost *)(uintptr_t)raw;
}

bool ff_vive_mpa_hist_remember(uint64_t raw, uint64_t saved, uint64_t extra)
{
    host(raw)->ops->remember(host(raw), saved, extra);
    return true;
}

bool ff_vive_mpa_hist_adu(uint64_t raw)
{
    host(raw)->ops->adu(host(raw));
    return true;
}

bool ff_vive_mpa_hist_part(uint64_t raw, uint64_t ch, uint64_t gr, uint64_t *bits)
{
    *bits = host(raw)->ops->part(host(raw), ch, gr);
    return true;
}

bool ff_vive_mpa_hist_conceal(uint64_t raw, uint64_t ch, uint64_t gr, uint64_t consumed, uint64_t *status)
{
    *status = host(raw)->ops->conceal(host(raw), ch, gr, consumed);
    return true;
}

bool ff_vive_mpa_hist_promote(uint64_t raw)
{
    host(raw)->ops->promote(host(raw));
    return true;
}

bool ff_vive_mpa_hist_seek(uint64_t raw, uint64_t delta, uint64_t *pos)
{
    *pos = host(raw)->ops->seek(host(raw), (int)delta);
    return true;
}

bool ff_vive_mpa_hist_align(uint64_t raw, uint64_t *pos, uint64_t *left)
{
    int next, remain;
    host(raw)->ops->align(host(raw), &next, &remain);
    *pos = next;
    *left = remain;
    return true;
}

bool ff_vive_mpa_hist_keep(uint64_t raw, uint64_t count)
{
    host(raw)->ops->keep(host(raw), count);
    return true;
}

bool ff_vive_mpa_hist_report(uint64_t raw, uint64_t old, uint64_t count)
{
    host(raw)->ops->report(host(raw), old, (int)count);
    return true;
}
