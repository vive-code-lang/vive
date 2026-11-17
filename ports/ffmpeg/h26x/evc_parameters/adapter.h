/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_evc_parameters.h>
#include <h26x_bit_context.h>

typedef struct EVCParameterJob {
    EVCParamSets *sets;
    void *pending;
} EVCParameterJob;

static inline EVCParameterJob *evc_job(uint64_t key)
{
    return (EVCParameterJob *)(uintptr_t)key;
}
static inline EVCParserSPS *evc_sps(uint64_t key) { return evc_job(key)->pending; }
static inline EVCParserPPS *evc_pps(uint64_t key) { return evc_job(key)->pending; }

#define EVC_MEMBER(name, ...) \
    bool ff_vive_evcps_##name(uint64_t job, __VA_ARGS__); \
    bool ff_vive_evcps_##name(uint64_t job, __VA_ARGS__)
#include <evc_parameter_members.h>
#undef EVC_MEMBER

bool ff_vive_evcps_reserve(uint64_t key, uint64_t picture, uint64_t *ok)
{
    EVCParameterJob *job = evc_job(key);
    job->pending = av_mallocz(picture ? sizeof(EVCParserPPS) : sizeof(EVCParserSPS));
    *ok = job->pending != NULL;
    return true;
}
bool ff_vive_evcps_discard(uint64_t key)
{
    av_freep(&evc_job(key)->pending);
    return true;
}
bool ff_vive_evcps_release(uint64_t key, uint64_t picture, uint64_t id)
{
    EVCParamSets *ps = evc_job(key)->sets;
    if (picture)
        av_freep(&ps->pps[id]);
    else
        av_freep(&ps->sps[id]);
    return true;
}
bool ff_vive_evcps_install(uint64_t key, uint64_t picture, uint64_t id)
{
    EVCParameterJob *job = evc_job(key);
    if (picture)
        job->sets->pps[id] = job->pending;
    else
        job->sets->sps[id] = job->pending;
    job->pending = NULL;
    return true;
}

static int evc_read_parameters(GetBitContext *gb, EVCParamSets *ps, int picture)
{
    FFViveH26xBits bits = ff_vive_h26x_bits(gb);
    EVCParameterJob job = { .sets = ps };
    uint64_t next, error;
    if (!vive_evc_ps_read(bits.data, bits.bytes, bits.pos, bits.limit, (uintptr_t)&job,
                          picture, &next, &error)) {
        av_free(job.pending);
        return AVERROR_BUG;
    }
    ff_vive_h26x_at(gb, next);
    return error == 2 ? AVERROR(ENOMEM) : error ? AVERROR_INVALIDDATA : 0;
}

int ff_evc_parse_sps(GetBitContext *gb, EVCParamSets *ps)
{
    return evc_read_parameters(gb, ps, 0);
}
int ff_evc_parse_pps(GetBitContext *gb, EVCParamSets *ps)
{
    return evc_read_parameters(gb, ps, 1);
}
void ff_evc_ps_free(EVCParamSets *ps)
{
    EVCParameterJob job = { .sets = ps };
    vive_evc_ps_close((uintptr_t)&job);
}
