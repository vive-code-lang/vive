/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "vive_hls_append.h"

static int hls_append_segment(AVFormatContext *s, HLSContext *hls, VariantStream *vs,
                              double duration, int64_t pos, int64_t size);

typedef struct HLSFilePattern {
    AVBPrint b;
    const char *value;
} HLSFilePattern;

bool ff_vive_hla_text(uint64_t ref, const uint8_t *p, size_t n)
{
    av_bprint_append_data(&((HLSFilePattern *)(uintptr_t)ref)->b, (const char *)p, n);
    return true;
}
bool ff_vive_hla_number(uint64_t ref, uint64_t value, uint64_t width)
{
    av_bprintf(&((HLSFilePattern *)(uintptr_t)ref)->b, "%0*"PRId64, (int)width, (int64_t)value);
    return true;
}
bool ff_vive_hla_string(uint64_t ref)
{
    HLSFilePattern *p = (HLSFilePattern *)(uintptr_t)ref;
    av_bprintf(&p->b, "%s", p->value);
    return true;
}
static int hls_replace_filename(char **out, const char *filename, char placeholder,
                                int numeric, int64_t number, const char *str)
{
    HLSFilePattern p = { .value = str };
    uint64_t count;
    int rc;
    av_bprint_init(&p.b, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_assert0(vive_hls_append_filename((uintptr_t)&p, (const uint8_t *)filename, strlen(filename),
                                       placeholder, numeric, number, &count));
    if (!av_bprint_is_complete(&p.b)) {
        av_bprint_finalize(&p.b, NULL);
        return AVERROR(ENOMEM);
    }
    rc = av_bprint_finalize(&p.b, out);
    return rc < 0 ? rc : (int)count;
}
static int replace_str_data_in_filename(char **s, const char *filename, char placeholder, const char *value)
{
    return hls_replace_filename(s, filename, placeholder, 0, 0, value);
}
static int replace_int_data_in_filename(char **s, const char *filename, char placeholder, int64_t number)
{
    return hls_replace_filename(s, filename, placeholder, 1, number, NULL);
}

typedef struct HLSAppendJob {
    AVFormatContext *s;
    VariantStream *vs;
    AVIOContext *in;
    char line[MAX_URL_SIZE];
} HLSAppendJob;

#define APPEND(ref) ((HLSAppendJob *)(uintptr_t)(ref))
bool ff_vive_hla_line(uint64_t ref, uint8_t *p, size_t size, uint64_t *len)
{
    *len = ff_get_chomp_line(APPEND(ref)->in, (char *)p, size);
    return true;
}
bool ff_vive_hla_eof(uint64_t ref, uint64_t *end)
{
    *end = !!avio_feof(APPEND(ref)->in);
    return true;
}
bool ff_vive_hla_sequence(uint64_t ref, uint64_t *seq)
{
    *seq = APPEND(ref)->vs->sequence;
    return true;
}
bool ff_vive_hla_set_sequence(uint64_t ref, uint64_t seq, uint64_t change)
{
    HLSAppendJob *j = APPEND(ref);
    HLSContext *hls = j->s->priv_data;
    if (change) {
        av_log(hls, AV_LOG_DEBUG, "Found playlist sequence number: %"PRId64"\n", (int64_t)seq);
        j->vs->sequence = seq;
    } else
        av_log(hls, AV_LOG_VERBOSE, "Found playlist sequence number was smaller than specified start sequence number: "
               "%"PRId64" < %"PRId64", omitting\n", (int64_t)seq, hls->start_sequence);
    return true;
}
bool ff_vive_hla_disc(uint64_t ref, uint64_t value)
{
    APPEND(ref)->vs->discontinuity = value;
    return true;
}
bool ff_vive_hla_duration(uint64_t ref, uint64_t at)
{
    APPEND(ref)->vs->duration = atof(APPEND(ref)->line + at);
    return true;
}
bool ff_vive_hla_key_field(uint64_t ref, uint64_t field, const uint8_t *data, size_t n)
{
    VariantStream *vs = APPEND(ref)->vs;
    char *dst = field ? vs->iv_string : vs->key_uri;
    size_t capacity = field ? sizeof(vs->iv_string) : sizeof(vs->key_uri);
    n = FFMIN(capacity - 1, n);
    memcpy(dst, data, n);
    dst[n] = 0;
    return true;
}
bool ff_vive_hla_date(uint64_t ref, uint64_t offset, uint64_t *ok, uint64_t *sec, uint64_t *fraction)
{
    struct tm t = {0};
    int y, m;
    double ms;
    *ok = sscanf(APPEND(ref)->line + offset, "%d-%d-%dT%d:%d:%d.%lf",
                 &y, &m, &t.tm_mday, &t.tm_hour, &t.tm_min, &t.tm_sec, &ms) == 7;
    *sec = *fraction = 0;
    if (*ok) {
        t.tm_year = y - 1900;
        t.tm_mon = m - 1;
        t.tm_isdst = -1;
        *sec = mktime(&t);
        *fraction = av_double2int(ms);
    }
    return true;
}
bool ff_vive_hla_set_file(uint64_t ref, uint64_t *ok)
{
    HLSAppendJob *job = APPEND(ref);
    char *name = av_strdup(job->line);
    *ok = !!name;
    if (name)
        ff_format_set_url(job->vs->avf, name);
    return true;
}
bool ff_vive_hla_subtitle(uint64_t ref, uint64_t idx, uint64_t *ok)
{
    VariantStream *vs = APPEND(ref)->vs;
    char *name = NULL;
    *ok = replace_int_data_in_filename(&name, av_basename(vs->vtt_basename), 'd', (int)idx) >= 0 && name;
    if (*ok)
        ff_format_set_url(vs->vtt_avf, name);
    return true;
}
bool ff_vive_hla_position(uint64_t ref, uint64_t *tell, uint64_t *start, uint64_t *duration)
{
    VariantStream *vs = APPEND(ref)->vs;
    *tell = avio_tell(vs->avf->pb);
    *start = vs->start_pos;
    *duration = av_double2int(vs->duration);
    return true;
}
bool ff_vive_hla_append(uint64_t ref, uint64_t pos, uint64_t size, uint64_t *rc)
{
    HLSAppendJob *job = APPEND(ref);
    job->vs->size = size;
    *rc = hls_append_segment(job->s, job->s->priv_data, job->vs, job->vs->duration, pos, size);
    return true;
}
bool ff_vive_hla_dated(uint64_t ref, uint64_t bits)
{
    APPEND(ref)->vs->last_segment->discont_program_date_time = av_int2double(bits);
    return true;
}
bool ff_vive_hla_advance(uint64_t ref, uint64_t pos)
{
    APPEND(ref)->vs->start_pos = pos;
    return true;
}

static int parse_playlist(AVFormatContext *s, const char *url, VariantStream *vs)
{
    HLSAppendJob job = { .s = s, .vs = vs };
    uint64_t status;
    int rc = ffio_open_whitelist(&job.in, url, AVIO_FLAG_READ, &s->interrupt_callback,
                                 NULL, s->protocol_whitelist, s->protocol_blacklist);
    if (rc < 0)
        return rc;
    av_assert0(vive_hls_append_parse((uintptr_t)&job, (uint8_t *)job.line, sizeof(job.line),
                                     vs->has_subtitle, AVERROR_INVALIDDATA, AVERROR(ENOMEM), &status));
    avio_close(job.in);
    return (int)status;
}

static const char *get_relative_url(const char *master_url, const char *media_url)
{
    uint64_t ok, offset;
    av_assert0(vive_hls_append_relative((const uint8_t *)master_url, strlen(master_url),
                                       (const uint8_t *)media_url, strlen(media_url), &ok, &offset));
    if (!ok) {
        av_log(NULL, AV_LOG_WARNING, "Unable to find relative url\n");
        return NULL;
    }
    return media_url + offset;
}
#undef APPEND
