/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFViveSEIState {
    H2645SEI *dst;
    const H2645SEI *src;
} FFViveSEIState;

static FFViveSEIState *csei_state(uint64_t job)
{
    return (FFViveSEIState *)(uintptr_t)job;
}

bool ff_vive_csei_dest_count(uint64_t job, uint64_t *count)
{
    *count = csei_state(job)->dst->unregistered.nb_buf_ref;
    return true;
}

bool ff_vive_csei_source_counts(uint64_t job, uint64_t *count, uint64_t *sets)
{
    FFViveSEIState *s = csei_state(job);
    *count = s->src->unregistered.nb_buf_ref;
    *sets = FF_ARRAY_ELEMS(s->dst->aom_film_grain.sets);
    return true;
}

#define CSEI_REPLACE(name, member) \
bool ff_vive_csei_##name(uint64_t job, uint64_t *error) \
{ \
    FFViveSEIState *s = csei_state(job); \
    *error = (int64_t)av_buffer_replace(&s->dst->member, s->src->member); \
    return true; \
}
CSEI_REPLACE(replace_cc, a53_caption.buf_ref)
CSEI_REPLACE(replace_lcevc, lcevc.info)
#undef CSEI_REPLACE

bool ff_vive_csei_replace_set(uint64_t job, uint64_t i, uint64_t *error)
{
    FFViveSEIState *s = csei_state(job);
    *error = (int64_t)av_buffer_replace(&s->dst->aom_film_grain.sets[i],
                                        s->src->aom_film_grain.sets[i]);
    return true;
}

bool ff_vive_csei_reserve_refs(uint64_t job, uint64_t n, uint64_t *error)
{
    H2645SEIUnregistered *u = &csei_state(job)->dst->unregistered;
    *error = (int64_t)av_reallocp_array(&u->buf_ref, n, sizeof(*u->buf_ref));
    return true;
}

bool ff_vive_csei_retain_ref(uint64_t job, uint64_t i, uint64_t *error)
{
    FFViveSEIState *s = csei_state(job);
    AVBufferRef *ref = av_buffer_ref(s->src->unregistered.buf_ref[i]);
    s->dst->unregistered.buf_ref[i] = ref;
    s->dst->unregistered.nb_buf_ref += !!ref;
    *error = ref ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_csei_copy_metadata(uint64_t job)
{
    FFViveSEIState *s = csei_state(job);
    s->dst->aom_film_grain.enable = s->src->aom_film_grain.enable;
    s->dst->ambient_viewing_environment = s->src->ambient_viewing_environment;
    s->dst->mastering_display = s->src->mastering_display;
    s->dst->content_light = s->src->content_light;
    return true;
}

bool ff_vive_csei_replace_grain(uint64_t job)
{
    FFViveSEIState *s = csei_state(job);
    av_refstruct_replace(&s->dst->film_grain_characteristics, s->src->film_grain_characteristics);
    return true;
}

bool ff_vive_csei_unref_user(uint64_t job, uint64_t i)
{
    av_buffer_unref(&csei_state(job)->dst->unregistered.buf_ref[i]);
    return true;
}

bool ff_vive_csei_clear_count(uint64_t job)
{
    csei_state(job)->dst->unregistered.nb_buf_ref = 0;
    return true;
}

bool ff_vive_csei_clear_allocation(uint64_t job)
{
    av_freep(&csei_state(job)->dst->unregistered.buf_ref);
    return true;
}

#define CSEI_CLEAR(name, member) \
bool ff_vive_csei_##name(uint64_t job) \
{ av_buffer_unref(&csei_state(job)->dst->member); return true; }
CSEI_CLEAR(clear_cc, a53_caption.buf_ref)
CSEI_CLEAR(clear_hdr_plus, dynamic_hdr_plus.info)
CSEI_CLEAR(clear_hdr_vivid, dynamic_hdr_vivid.info)
CSEI_CLEAR(clear_lcevc, lcevc.info)
#undef CSEI_CLEAR

bool ff_vive_csei_clear_presence(uint64_t job)
{
    H2645SEI *s = csei_state(job)->dst;
    s->ambient_viewing_environment.present = 0;
    s->mastering_display.present = 0;
    s->content_light.present = 0;
    return true;
}

bool ff_vive_csei_clear_grain(uint64_t job)
{
    av_refstruct_unref(&csei_state(job)->dst->film_grain_characteristics);
    return true;
}

bool ff_vive_csei_clear_grain_sets(uint64_t job)
{
    ff_aom_uninit_film_grain_params(&csei_state(job)->dst->aom_film_grain);
    return true;
}

int ff_h2645_sei_ctx_replace(H2645SEI *dst, const H2645SEI *src)
{
    FFViveSEIState s = { dst, src };
    uint64_t status;
    return vive_sei_replace((uintptr_t)&s, &status) ? (int)status : AVERROR_INVALIDDATA;
}

void ff_h2645_sei_reset(H2645SEI *sei)
{
    FFViveSEIState s = { .dst = sei };
    vive_sei_reset((uintptr_t)&s);
}
