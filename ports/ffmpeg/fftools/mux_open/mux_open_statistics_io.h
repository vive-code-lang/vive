/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

#include "mux_open_accessors.h"

bool vmo_unescape_set_pdst_value(uint64_t state)
{
    ViveMuxUnescape *s = (ViveMuxUnescape *)(uintptr_t)state;
    s->str = *s->pstr;
    *s->pdst = NULL;
    s->len = strlen(s->str);
    return true;
}

VIVE_MUX_READ(vmo_unescape_has_len, ViveMuxUnescape, !!(s->len))

VIVE_MUX_APPLY(vmo_unescape_malloc, ViveMuxUnescape, (s->dst = av_malloc(s->len + 1)))

VIVE_MUX_READ(vmo_unescape_has_dst, ViveMuxUnescape, !!(s->dst))

VIVE_MUX_APPLY(vmo_unescape_set_idx, ViveMuxUnescape, (s->idx = 0))

VIVE_MUX_READ(vmo_unescape_has_str_value, ViveMuxUnescape, !!(*s->str))

VIVE_MUX_READ(vmo_unescape_read_str_at, ViveMuxUnescape, (uint64_t)(s->str[0]))

VIVE_MUX_READ(vmo_unescape_str_at, ViveMuxUnescape, !!(s->str[1]))

VIVE_MUX_APPLY(vmo_unescape_advance_str, ViveMuxUnescape, (s->str++))

VIVE_MUX_READ(vmo_unescape_read_str_value, ViveMuxUnescape, (uint64_t)(*s->str))

VIVE_MUX_READ(vmo_unescape_read_delim, ViveMuxUnescape, (uint64_t)(s->delim))

VIVE_MUX_APPLY(vmo_unescape_set_dst_at, ViveMuxUnescape, (s->dst[s->idx] = *s->str))

VIVE_MUX_APPLY(vmo_unescape_idx_str, ViveMuxUnescape, (s->idx++, s->str++))

VIVE_MUX_READ(vmo_unescape_has_idx, ViveMuxUnescape, !!(s->idx))

VIVE_MUX_APPLY(vmo_unescape_freep, ViveMuxUnescape, (av_freep(&s->dst)))

bool vmo_unescape_set_dst_at_2(uint64_t state)
{
    ViveMuxUnescape *s = (ViveMuxUnescape *)(uintptr_t)state;
    s->dst[s->idx] = 0;
    *s->pdst    = s->dst;
    *s->dst_len = s->idx;
    *s->pstr    = s->str;
    return true;
}

static const struct {
        enum EncStatsType  type;
        const char        *str;
        unsigned           pre_only:1;
        unsigned           post_only:1;
        unsigned           need_input_data:1;
    } vmo_enc_stats_init_fmt_specs[] = {
        { ENC_STATS_FILE_IDX,       "fidx"                      },
        { ENC_STATS_STREAM_IDX,     "sidx"                      },
        { ENC_STATS_FRAME_NUM,      "n"                         },
        { ENC_STATS_FRAME_NUM_IN,   "ni",       0, 0, 1         },
        { ENC_STATS_TIMEBASE,       "tb"                        },
        { ENC_STATS_TIMEBASE_IN,    "tbi",      0, 0, 1         },
        { ENC_STATS_PTS,            "pts"                       },
        { ENC_STATS_PTS_TIME,       "t"                         },
        { ENC_STATS_PTS_IN,         "ptsi",     0, 0, 1         },
        { ENC_STATS_PTS_TIME_IN,    "ti",       0, 0, 1         },
        { ENC_STATS_DTS,            "dts",      0, 1            },
        { ENC_STATS_DTS_TIME,       "dt",       0, 1            },
        { ENC_STATS_SAMPLE_NUM,     "sn",       1               },
        { ENC_STATS_NB_SAMPLES,     "samp",     1               },
        { ENC_STATS_PKT_SIZE,       "size",     0, 1            },
        { ENC_STATS_BITRATE,        "br",       0, 1            },
        { ENC_STATS_AVG_BITRATE,    "abr",      0, 1            },
        { ENC_STATS_KEYFRAME,       "key",      0, 1            },
    };

VIVE_MUX_APPLY(vmo_stats_init_next, ViveMuxEncStatsInit, (s->next = s->fmt_spec))

VIVE_MUX_READ(vmo_stats_has_next_value, ViveMuxEncStatsInit, !!(*s->next))

VIVE_MUX_APPLY(vmo_stats_unescape, ViveMuxEncStatsInit, (s->ret = unescape(&s->val, &s->val_len, &s->next, '{')))

VIVE_MUX_READ(vmo_stats_read_ret, ViveMuxEncStatsInit, (uint64_t)(s->ret))

VIVE_MUX_READ(vmo_stats_has_val, ViveMuxEncStatsInit, !!(s->val))

VIVE_MUX_APPLY(vmo_stats_grow_array, ViveMuxEncStatsInit, (s->ret = GROW_ARRAY(s->es->components, s->es->nb_components)))

VIVE_MUX_APPLY(vmo_stats_freep, ViveMuxEncStatsInit, (av_freep(&s->val)))

bool vmo_stats_set_c(uint64_t state)
{
    ViveMuxEncStatsInit *s = (ViveMuxEncStatsInit *)(uintptr_t)state;
    s->c          = &s->es->components[s->es->nb_components - 1];
    s->c->type    = ENC_STATS_LITERAL;
    s->c->str     = s->val;
    s->c->str_len = s->val_len;
    return true;
}

bool vmo_stats_advance_next(uint64_t state)
{
    ViveMuxEncStatsInit *s = (ViveMuxEncStatsInit *)(uintptr_t)state;
    s->next++;
    s->ret = unescape(&s->val, &s->val_len, &s->next, '}');
    return true;
}

bool vmo_stats_log_empty_formatting_directive_in(uint64_t state)
{
    ViveMuxEncStatsInit *s = (ViveMuxEncStatsInit *)(uintptr_t)state;
    av_log(NULL, AV_LOG_ERROR,
                       "Empty formatting directive in: %s\n", s->fmt_spec);
    return true;
}

bool vmo_stats_log_missing_closing_brace_in(uint64_t state)
{
    ViveMuxEncStatsInit *s = (ViveMuxEncStatsInit *)(uintptr_t)state;
    av_log(NULL, AV_LOG_ERROR,
                       "Missing closing brace in: %s\n", s->fmt_spec);
    s->ret = AVERROR(EINVAL);
    return true;
}

bool vmo_stats_advance_next_2(uint64_t state)
{
    ViveMuxEncStatsInit *s = (ViveMuxEncStatsInit *)(uintptr_t)state;
    s->next++;
    s->ret = GROW_ARRAY(s->es->components, s->es->nb_components);
    return true;
}

VIVE_MUX_APPLY(vmo_stats_set_c_2, ViveMuxEncStatsInit, (s->c = &s->es->components[s->es->nb_components - 1]))

VIVE_MUX_APPLY(vmo_stats_init_i, ViveMuxEncStatsInit, (s->i = 0))

VIVE_MUX_READ(vmo_stats_i_below_ff_array_elems, ViveMuxEncStatsInit, !!(s->i < FF_ARRAY_ELEMS(vmo_enc_stats_init_fmt_specs)))

VIVE_MUX_READ(vmo_stats_strcmp, ViveMuxEncStatsInit, !!(strcmp(s->val, vmo_enc_stats_init_fmt_specs[s->i].str)))

VIVE_MUX_READ(vmo_stats_has_pre, ViveMuxEncStatsInit, !!(s->pre))

VIVE_MUX_READ(vmo_stats_has_fmt_specs_at_post_only, ViveMuxEncStatsInit, !!(vmo_enc_stats_init_fmt_specs[s->i].post_only))

VIVE_MUX_READ(vmo_stats_has_fmt_specs_at_pre_only, ViveMuxEncStatsInit, !!(vmo_enc_stats_init_fmt_specs[s->i].pre_only))

bool vmo_stats_log_format_directive_may_only_be_used_encoding(uint64_t state)
{
    ViveMuxEncStatsInit *s = (ViveMuxEncStatsInit *)(uintptr_t)state;
    av_log(NULL, AV_LOG_ERROR,
                               "Format directive '%s' may only be used %s-encoding\n",
                               s->val, s->pre ? "post" : "pre");
    s->ret = AVERROR(EINVAL);
    return true;
}

VIVE_MUX_APPLY(vmo_stats_set_c_type, ViveMuxEncStatsInit, (s->c->type = vmo_enc_stats_init_fmt_specs[s->i].type))

VIVE_MUX_READ(vmo_stats_has_fmt_specs_at_need_input_data, ViveMuxEncStatsInit, !!(vmo_enc_stats_init_fmt_specs[s->i].need_input_data))

VIVE_MUX_READ(vmo_stats_has_ost_ist, ViveMuxEncStatsInit, !!(s->ost->ist))

bool vmo_stats_log_format_directive_is_unavailable_because(uint64_t state)
{
    ViveMuxEncStatsInit *s = (ViveMuxEncStatsInit *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_WARNING,
                               "Format directive '%s' is unavailable, because "
                               "this output stream has no associated input stream\n",
                               s->val);
    return true;
}

VIVE_MUX_APPLY(vmo_stats_advance_i, ViveMuxEncStatsInit, (s->i++))

VIVE_MUX_READ(vmo_stats_has_c_type, ViveMuxEncStatsInit, !!(s->c->type))

bool vmo_stats_log_invalid_format_directive(uint64_t state)
{
    ViveMuxEncStatsInit *s = (ViveMuxEncStatsInit *)(uintptr_t)state;
    av_log(NULL, AV_LOG_ERROR, "Invalid format directive: %s\n", s->val);
    s->ret = AVERROR(EINVAL);
    return true;
}

VIVE_MUX_APPLY(vmo_stats_pthread_mutex_init, ViveMuxEncStatsInit, (s->ret = pthread_mutex_init(&s->es->lock, NULL)))

VIVE_MUX_READ(vmo_stats_has_ret, ViveMuxEncStatsInit, !!(s->ret))

VIVE_MUX_READ(vmo_stats_read_averror, ViveMuxEncStatsInit, (uint64_t)(AVERROR(s->ret)))

bool vmo_stats_set_es_lock_initialized(uint64_t state)
{
    ViveMuxEncStatsInit *s = (ViveMuxEncStatsInit *)(uintptr_t)state;
    s->es->lock_initialized = 1;
    s->ret = enc_stats_get_file(&s->es->io, s->path);
    return true;
}

VIVE_MUX_APPLY(vmo_statsfile_init_i, ViveMuxEncStatsGetFile, (s->i = 0))

VIVE_MUX_READ(vmo_statsfile_i_below_nb_enc_stats_files, ViveMuxEncStatsGetFile, !!(s->i < nb_enc_stats_files))

VIVE_MUX_READ(vmo_statsfile_strcmp, ViveMuxEncStatsGetFile, !!(strcmp(s->path, enc_stats_files[s->i].path)))

VIVE_MUX_APPLY(vmo_statsfile_set_io_value, ViveMuxEncStatsGetFile, (*s->io = enc_stats_files[s->i].io))

VIVE_MUX_APPLY(vmo_statsfile_advance_i, ViveMuxEncStatsGetFile, (s->i++))

VIVE_MUX_APPLY(vmo_statsfile_grow_array, ViveMuxEncStatsGetFile, (s->ret = GROW_ARRAY(enc_stats_files, nb_enc_stats_files)))

VIVE_MUX_READ(vmo_statsfile_read_ret, ViveMuxEncStatsGetFile, (uint64_t)(s->ret))

bool vmo_statsfile_set_esf(uint64_t state)
{
    ViveMuxEncStatsGetFile *s = (ViveMuxEncStatsGetFile *)(uintptr_t)state;
    s->esf = &enc_stats_files[nb_enc_stats_files - 1];
    s->ret = avio_open2(&s->esf->io, s->path, AVIO_FLAG_WRITE, &int_cb, NULL);
    return true;
}

bool vmo_statsfile_log_error_opening_stats_file(uint64_t state)
{
    ViveMuxEncStatsGetFile *s = (ViveMuxEncStatsGetFile *)(uintptr_t)state;
    av_log(NULL, AV_LOG_ERROR, "Error opening stats file '%s': %s\n",
                   s->path, av_err2str(s->ret));
    return true;
}

VIVE_MUX_APPLY(vmo_statsfile_strdup, ViveMuxEncStatsGetFile, (s->esf->path = av_strdup(s->path)))

VIVE_MUX_READ(vmo_statsfile_has_esf_path, ViveMuxEncStatsGetFile, !!(s->esf->path))

VIVE_MUX_APPLY(vmo_statsfile_set_io_value_2, ViveMuxEncStatsGetFile, (*s->io = s->esf->io))

VIVE_MUX_APPLY(vmo_closestats_init_i, ViveMuxOfEncStatsClose, (s->i = 0))

VIVE_MUX_READ(vmo_closestats_i_below_nb_enc_stats_files, ViveMuxOfEncStatsClose, !!(s->i < nb_enc_stats_files))

bool vmo_closestats_freep(uint64_t state)
{
    ViveMuxOfEncStatsClose *s = (ViveMuxOfEncStatsClose *)(uintptr_t)state;
    av_freep(&enc_stats_files[s->i].path);
    avio_closep(&enc_stats_files[s->i].io);
    return true;
}

VIVE_MUX_APPLY(vmo_closestats_advance_i, ViveMuxOfEncStatsClose, (s->i++))

bool vmo_closestats_freep_2(uint64_t state)
{
    av_freep(&enc_stats_files);
    nb_enc_stats_files = 0;
    return true;
}
