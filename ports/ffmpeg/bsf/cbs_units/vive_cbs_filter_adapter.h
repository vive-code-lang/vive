/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_cbs_job.h>

static FilterUnitsContext *vive_filter_units(uint64_t ref)
{
    return vive_cbs_job(ref)->bsf->priv_data;
}

static const char *vive_filter_option(uint64_t ref, uint64_t mode)
{
    FilterUnitsContext *s = vive_filter_units(ref);
    return mode == PASS ? s->pass_types : s->remove_types;
}

bool ff_vive_cbs_option_char(uint64_t ref, uint64_t mode, uint64_t at, uint64_t *byte)
{
    *byte = (unsigned char)vive_filter_option(ref, mode)[at];
    return true;
}

bool ff_vive_cbs_option_number(uint64_t ref, uint64_t mode, uint64_t at,
                               uint64_t *value, uint64_t *end)
{
    const char *option = vive_filter_option(ref, mode);
    char *next;
    *value = strtol(option + at, &next, 0);
    *end = next - option;
    return next != option + at;
}

bool ff_vive_cbs_allocate_types(uint64_t ref, uint64_t count)
{
    FilterUnitsContext *s = vive_filter_units(ref);
    s->type_list = av_malloc_array(count, sizeof(*s->type_list));
    return vive_cbs_status(vive_cbs_job(ref), s->type_list ? 0 : AVERROR(ENOMEM));
}

bool ff_vive_cbs_put_type(uint64_t ref, uint64_t index, uint64_t value)
{
    vive_filter_units(ref)->type_list[index] = value;
    return true;
}

bool ff_vive_cbs_get_type(uint64_t ref, uint64_t index, uint64_t *value)
{
    *value = vive_filter_units(ref)->type_list[index];
    return true;
}

bool ff_vive_cbs_raw_units(uint64_t ref)
{
    FilterUnitsContext *s = vive_filter_units(ref);
    s->cbc->decompose_unit_types = s->type_list;
    s->cbc->nb_decompose_unit_types = 0;
    return true;
}

bool ff_vive_cbs_discard_frames(uint64_t ref)
{
    FilterUnitsContext *s = vive_filter_units(ref);
    ff_cbs_discard_units(s->cbc, &s->fragment, s->discard, s->discard_flags);
    return true;
}

bool ff_vive_cbs_delete_unit(uint64_t ref, uint64_t index)
{
    ff_cbs_delete_unit(vive_cbs_job(ref)->fragment, index);
    return true;
}

bool ff_vive_cbs_retry(uint64_t ref)
{
    vive_cbs_job(ref)->error = AVERROR(EAGAIN);
    return true;
}

static int filter_units_init(AVBSFContext *bsf)
{
    FilterUnitsContext *s = bsf->priv_data;
    ViveCBSJob j = { bsf, NULL, &s->cbc, &s->cbc, &s->fragment, AVERROR(EINVAL) };
    uint64_t mode, count;
    if (!vive_cbs_units_init((uintptr_t)&j, !!s->pass_types, !!s->remove_types,
                             s->discard == AVDISCARD_NONE, !!bsf->par_in->extradata,
                             &mode, &count))
        return j.error;
    s->passthrough = mode == 3;
    s->mode = s->passthrough ? NOOP : mode;
    s->nb_types = count;
    return 0;
}

static int filter_units_filter(AVBSFContext *bsf, AVPacket *pkt)
{
    FilterUnitsContext *s = bsf->priv_data;
    ViveCBSJob j = { bsf, pkt, &s->cbc, &s->cbc, &s->fragment, AVERROR(EINVAL) };
    return vive_cbs_units_packet((uintptr_t)&j, s->passthrough ? 3 : s->mode,
                                 s->nb_types) ? 0 : j.error;
}
