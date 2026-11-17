/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "vive_hls_manifest.h"

typedef struct HLSManifestRead {
    HLSContext *c;
    struct playlist *pls;
    AVIOContext *in;
    const char *url;
    char line[MAX_URL_SIZE];
    struct variant_info variant;
    struct key_info key;
    struct rendition_info rendition;
    struct init_section_info map;
    uint8_t iv[16];
    struct segment *init;
    struct segment **previous;
    int nprevious;
    int64_t first_sequence;
} HLSManifestRead;

#define HLM(ref) ((HLSManifestRead *)(uintptr_t)(ref))
#define HSEG(ref) ((struct segment *)(uintptr_t)(ref))

bool ff_vive_hlm_line(uint64_t ref, uint8_t *line, size_t cap, uint64_t *len)
{
    *len = ff_get_chomp_line(HLM(ref)->in, (char *)line, cap);
    return true;
}

bool ff_vive_hlm_eof(uint64_t ref, uint64_t *eof)
{
    *eof = avio_feof(HLM(ref)->in) != 0;
    return true;
}

bool ff_vive_hlm_begin(uint64_t ref)
{
    HLSManifestRead *r = HLM(ref);
    if (r->pls) {
        r->first_sequence = r->pls->start_seq_no;
        r->previous = r->pls->segments;
        r->nprevious = r->pls->n_segments;
        r->pls->segments = NULL;
        r->pls->n_segments = r->pls->finished = 0;
        r->pls->type = PLS_TYPE_UNSPECIFIED;
    }
    return true;
}

bool ff_vive_hlm_clear(uint64_t ref, uint64_t tag)
{
    HLSManifestRead *r = HLM(ref);
    switch (tag) {
    case 1: memset(&r->variant, 0, sizeof(r->variant)); break;
    case 2: memset(&r->key, 0, sizeof(r->key)); break;
    case 3: memset(&r->rendition, 0, sizeof(r->rendition)); break;
    case 7: memset(&r->map, 0, sizeof(r->map)); break;
    }
    return true;
}

bool ff_vive_hlm_attr(uint64_t ref, uint64_t id, const uint8_t *src, size_t n)
{
    HLSManifestRead *r = HLM(ref);
    char *dst;
    size_t capacity;
#define ATTRIBUTE(num, field) case num: dst = r->field; capacity = sizeof(r->field); break
    switch (id) {
    ATTRIBUTE(1, variant.bandwidth);
    ATTRIBUTE(2, variant.audio);
    ATTRIBUTE(3, variant.video);
    ATTRIBUTE(4, variant.subtitles);
    ATTRIBUTE(5, key.method);
    ATTRIBUTE(6, key.uri);
    ATTRIBUTE(7, key.iv);
    ATTRIBUTE(8, rendition.type);
    ATTRIBUTE(9, rendition.uri);
    ATTRIBUTE(10, rendition.group_id);
    ATTRIBUTE(11, rendition.language);
    ATTRIBUTE(12, rendition.assoc_language);
    ATTRIBUTE(13, rendition.name);
    ATTRIBUTE(14, rendition.defaultr);
    ATTRIBUTE(15, rendition.forced);
    ATTRIBUTE(16, rendition.characteristics);
    ATTRIBUTE(17, map.uri);
    ATTRIBUTE(18, map.byterange);
    default: return false;
    }
#undef ATTRIBUTE
    n = FFMIN(n, capacity - 1);
    memcpy(dst, src, n);
    dst[n] = 0;
    return true;
}

bool ff_vive_hlm_read_iv(uint64_t ref)
{
    HLSManifestRead *r = HLM(ref);
    ff_hex_to_data(r->iv, r->key.iv + 2);
    return true;
}

bool ff_vive_hlm_variant(uint64_t ref, uint64_t *ok)
{
    HLSManifestRead *r = HLM(ref);
    *ok = !!new_variant(r->c, &r->variant, r->line, r->url);
    return true;
}

bool ff_vive_hlm_rendition(uint64_t ref)
{
    HLSManifestRead *r = HLM(ref);
    new_rendition(r->c, &r->rendition, r->url);
    return true;
}

bool ff_vive_hlm_ensure(uint64_t ref, uint64_t *rc)
{
    HLSManifestRead *r = HLM(ref);
    *rc = ensure_playlist(r->c, &r->pls, r->url);
    return true;
}

bool ff_vive_hlm_property(uint64_t ref, uint64_t field, uint64_t value)
{
    HLSManifestRead *r = HLM(ref);
    switch (field) {
    case 0: r->pls->target_duration = value; break;
    case 1: r->pls->start_seq_no = value; break;
    case 2: r->pls->type = value; break;
    case 3: r->pls->time_offset_flag = 1; r->pls->start_time_offset = value; break;
    case 4: if (r->pls) r->pls->finished = value; break;
    case 5: r->init->key_type = value; break;
    }
    return true;
}

bool ff_vive_hlm_alloc(uint64_t ref, uint64_t init, uint64_t *seg)
{
    HLSManifestRead *r = HLM(ref);
    *seg = (uintptr_t)(init ? new_init_section(r->pls, &r->map, r->url) :
                             av_mallocz(sizeof(struct segment)));
    return true;
}

bool ff_vive_hlm_free(uint64_t ref, uint64_t seg, uint64_t init)
{
    struct segment *s = HSEG(seg);
    if (init)
        HLM(ref)->pls->n_init_sections--;
    av_free(s->key);
    av_free(s->url);
    av_free(s);
    return true;
}

bool ff_vive_hlm_iv(uint64_t ref, uint64_t seg, uint64_t explicit_iv)
{
    HLSManifestRead *r = HLM(ref);
    if (explicit_iv) {
        memcpy(HSEG(seg)->iv, r->iv, 16);
    } else {
        memset(HSEG(seg)->iv, 0, 8);
        AV_WB64(HSEG(seg)->iv + 8, r->pls->start_seq_no + (uint64_t)r->pls->n_segments);
    }
    return true;
}

bool ff_vive_hlm_resolve(uint64_t ref, uint64_t seg, uint64_t key, uint64_t *status)
{
    HLSManifestRead *r = HLM(ref);
    char dest[MAX_URL_SIZE];
    char **p = key ? &HSEG(seg)->key : &HSEG(seg)->url;
    ff_make_absolute_url(dest, sizeof(dest), r->url, key ? r->key.uri : r->line);
    if (!dest[0])
        *status = AVERROR_INVALIDDATA;
    else
        *status = (*p = av_strdup(dest)) ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_hlm_validate(uint64_t ref, uint64_t seg, uint64_t *status)
{
    HLSManifestRead *r = HLM(ref);
    *status = test_segment(r->c->ctx, r->pls->ctx ? r->pls->ctx->iformat : NULL, r->pls, HSEG(seg));
    return true;
}

bool ff_vive_hlm_init(uint64_t ref, uint64_t seg)
{
    HLM(ref)->init = HSEG(seg);
    return true;
}

bool ff_vive_hlm_commit(uint64_t ref, uint64_t seg, uint64_t duration, uint64_t method,
                        uint64_t size, uint64_t offset)
{
    HLSManifestRead *r = HLM(ref);
    struct segment *s = HSEG(seg);
    s->duration = duration;
    s->key_type = method;
    s->size = size;
    s->url_offset = offset;
    s->init_section = r->init;
    dynarray_add(&r->pls->segments, &r->pls->n_segments, s);
    return true;
}

bool ff_vive_hlm_float(uint64_t ref, uint64_t at, uint64_t single, uint64_t *bits)
{
    const char *value = HLM(ref)->line + at;
    *bits = single ? av_float2int(strtof(value, NULL)) : av_double2int(atof(value));
    return true;
}

bool ff_vive_hlm_notice(uint64_t ref, uint64_t kind, uint64_t arg)
{
    HLSManifestRead *r = HLM(ref);
    switch (kind) {
    case 0: av_log(r->c->ctx, AV_LOG_DEBUG, "MEDIA-SEQUENCE higher than INT64_MAX/2, mask out the highest bit\n"); break;
    case 1: av_log(r->c->ctx, AV_LOG_WARNING, "#EXT-X-START value isinvalid, it will be ignored"); break;
    case 2: av_log(r->c->ctx, AV_LOG_VERBOSE, "Skip ('%s')\n", r->line); break;
    case 3: av_log(r->c->ctx, AV_LOG_WARNING, "EXTINF %f unsupported\n", av_int2double(arg) / AV_TIME_BASE); break;
    case 5: av_log(r->c->ctx, AV_LOG_WARNING, "Media sequence changed unexpectedly: (%"PRId64" -> %"PRId64")\n", r->first_sequence, r->pls->start_seq_no); break;
    case 4: av_log(r->c->ctx, AV_LOG_WARNING, "Cannot get correct #EXTINF value of segment %s, set to default value to 1ms.\n", HSEG(arg)->url); break;
    }
    return true;
}

bool ff_vive_hlm_history(uint64_t ref, uint64_t *previous, uint64_t *count,
                         uint64_t *start, uint64_t *first, uint64_t *timestamp)
{
    HLSManifestRead *r = HLM(ref);
    *previous = !!r->previous;
    *count = r->nprevious;
    *start = r->pls ? r->pls->start_seq_no : 0;
    *first = r->first_sequence;
    *timestamp = r->c->first_timestamp;
    return true;
}

bool ff_vive_hlm_history_time(uint64_t ref, uint64_t i, uint64_t *duration)
{
    *duration = HLM(ref)->previous[i]->duration;
    return true;
}

bool ff_vive_hlm_history_update(uint64_t ref, uint64_t time)
{
    HLSManifestRead *r = HLM(ref);
    av_log(r->c->ctx, AV_LOG_DEBUG, "Media sequence change (%"PRId64" -> %"PRId64")"
           " reflected in first_timestamp: %"PRId64" -> %"PRId64"\n", r->first_sequence,
           r->pls->start_seq_no, r->c->first_timestamp, (int64_t)time);
    r->c->first_timestamp = time;
    return true;
}

bool ff_vive_hlm_finish(uint64_t ref)
{
    HLSManifestRead *r = HLM(ref);
    if (r->previous) {
        free_segment_dynarray(r->previous, r->nprevious);
        av_freep(&r->previous);
    }
    if (r->pls)
        r->pls->last_load_time = av_gettime_relative();
    return true;
}

static int hls_manifest_read(HLSContext *c, const char *url, struct playlist *pls, AVIOContext *in)
{
    HLSManifestRead job = { .c = c, .url = url, .pls = pls, .in = in };
    uint8_t attr[MAX_URL_SIZE];
    uint64_t status;
    av_assert0(vive_hls_manifest_parse((uintptr_t)&job, (uint8_t *)job.line, sizeof(job.line),
                                      attr, sizeof(attr), AVERROR_INVALIDDATA, AVERROR(ENOMEM), &status));
    /* A failing refresh still owns the detached old segment list. */
    if (job.previous) {
        free_segment_dynarray(job.previous, job.nprevious);
        av_free(job.previous);
    }
    return (int)status;
}
#undef HLM
#undef HSEG
