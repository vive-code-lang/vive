/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

#include "mux_open_accessors.h"

bool vmo_keylist_init_n(uint64_t state)
{
    ViveMuxParseForcedKeyFrames *s = (ViveMuxParseForcedKeyFrames *)(uintptr_t)state;
    s->n = 1;
    s->index = 0;
    return true;
}

VIVE_MUX_APPLY(vmo_keylist_set_p, ViveMuxParseForcedKeyFrames, (s->p = s->spec))

VIVE_MUX_READ(vmo_keylist_has_p_value, ViveMuxParseForcedKeyFrames, !!(*s->p))

VIVE_MUX_READ(vmo_keylist_read_p_value, ViveMuxParseForcedKeyFrames, (uint64_t)(*s->p))

VIVE_MUX_APPLY(vmo_keylist_advance_n, ViveMuxParseForcedKeyFrames, (s->n++))

VIVE_MUX_APPLY(vmo_keylist_advance_p, ViveMuxParseForcedKeyFrames, (s->p++))

bool vmo_keylist_set_size(uint64_t state)
{
    ViveMuxParseForcedKeyFrames *s = (ViveMuxParseForcedKeyFrames *)(uintptr_t)state;
    s->size = s->n;
    s->pts = av_malloc_array(s->size, sizeof(*s->pts));
    return true;
}

VIVE_MUX_READ(vmo_keylist_has_pts, ViveMuxParseForcedKeyFrames, !!(s->pts))

VIVE_MUX_APPLY(vmo_keylist_set_i, ViveMuxParseForcedKeyFrames, (s->i = 0))

VIVE_MUX_READ(vmo_keylist_i_below_n, ViveMuxParseForcedKeyFrames, !!(s->i < s->n))

VIVE_MUX_APPLY(vmo_keylist_strchr, ViveMuxParseForcedKeyFrames, (s->next = strchr(s->p, ',')))

VIVE_MUX_READ(vmo_keylist_has_next, ViveMuxParseForcedKeyFrames, !!(s->next))

VIVE_MUX_APPLY(vmo_keylist_set_advance_next_value, ViveMuxParseForcedKeyFrames, (*s->next++ = 0))

VIVE_MUX_READ(vmo_keylist_read_strstr_chapters, ViveMuxParseForcedKeyFrames, (uint64_t)(strstr(s->p, "chapters")))

VIVE_MUX_READ(vmo_keylist_read_p, ViveMuxParseForcedKeyFrames, (uintptr_t)(s->p))

bool vmo_keylist_init_ch(uint64_t state)
{
    ViveMuxParseForcedKeyFrames *s = (ViveMuxParseForcedKeyFrames *)(uintptr_t)state;
    s->ch = s->mux->fc->chapters;
    s->nb_ch = s->mux->fc->nb_chapters;
    return true;
}

VIVE_MUX_READ(vmo_keylist_nb_ch_above_int_max_minus_size, ViveMuxParseForcedKeyFrames, !!(s->nb_ch > INT_MAX - s->size))

VIVE_MUX_APPLY(vmo_keylist_averror, ViveMuxParseForcedKeyFrames, (s->ret = AVERROR(ERANGE)))

bool vmo_keylist_set_size_2(uint64_t state)
{
    ViveMuxParseForcedKeyFrames *s = (ViveMuxParseForcedKeyFrames *)(uintptr_t)state;
    s->size += s->nb_ch - 1;
    s->pts = av_realloc_f(s->pts, s->size, sizeof(*s->pts));
    return true;
}

VIVE_MUX_READ(vmo_keylist_p_at, ViveMuxParseForcedKeyFrames, !!(s->p[8]))

VIVE_MUX_APPLY(vmo_keylist_parse_time, ViveMuxParseForcedKeyFrames, (s->ret = av_parse_time(&s->t, s->p + 8, 1)))

VIVE_MUX_READ(vmo_keylist_read_ret, ViveMuxParseForcedKeyFrames, (uint64_t)(s->ret))

bool vmo_keylist_log_invalid_chapter_time_offset(uint64_t state)
{
    ViveMuxParseForcedKeyFrames *s = (ViveMuxParseForcedKeyFrames *)(uintptr_t)state;
    av_log(s->log, AV_LOG_ERROR,
                               "Invalid chapter time offset: %s\n", s->p + 8);
    return true;
}

VIVE_MUX_APPLY(vmo_keylist_set_t, ViveMuxParseForcedKeyFrames, (s->t = 0))

VIVE_MUX_APPLY(vmo_keylist_set_j, ViveMuxParseForcedKeyFrames, (s->j = 0))

VIVE_MUX_READ(vmo_keylist_j_below_nb_ch, ViveMuxParseForcedKeyFrames, !!(s->j < s->nb_ch))

bool vmo_keylist_assert1(uint64_t state)
{
    ViveMuxParseForcedKeyFrames *s = (ViveMuxParseForcedKeyFrames *)(uintptr_t)state;
    s->c = s->ch[s->j];
    av_assert1(s->index < s->size);
    s->pts[s->index++] = av_rescale_q(s->c->start, s->c->time_base,
                                                AV_TIME_BASE_Q) + s->t;
    return true;
}

VIVE_MUX_APPLY(vmo_keylist_advance_j, ViveMuxParseForcedKeyFrames, (s->j++))

bool vmo_keylist_assert1_2(uint64_t state)
{
    ViveMuxParseForcedKeyFrames *s = (ViveMuxParseForcedKeyFrames *)(uintptr_t)state;
    av_assert1(s->index < s->size);
    s->ret = av_parse_time(&s->t, s->p, 1);
    return true;
}

VIVE_MUX_APPLY(vmo_keylist_log_invalid_keyframe_time, ViveMuxParseForcedKeyFrames, (av_log(s->log, AV_LOG_ERROR, "Invalid keyframe time: %s\n", s->p)))

VIVE_MUX_APPLY(vmo_keylist_set_pts_at, ViveMuxParseForcedKeyFrames, (s->pts[s->index++] = s->t))

VIVE_MUX_APPLY(vmo_keylist_set_p_2, ViveMuxParseForcedKeyFrames, (s->p = s->next))

VIVE_MUX_APPLY(vmo_keylist_advance_i, ViveMuxParseForcedKeyFrames, (s->i++))

bool vmo_keylist_assert0(uint64_t state)
{
    ViveMuxParseForcedKeyFrames *s = (ViveMuxParseForcedKeyFrames *)(uintptr_t)state;
    av_assert0(s->index == s->size);
    qsort(s->pts, s->size, sizeof(*s->pts), compare_int64);
    s->kf->nb_pts = s->size;
    s->kf->pts    = s->pts;
    return true;
}

VIVE_MUX_APPLY(vmo_keylist_freep, ViveMuxParseForcedKeyFrames, (av_freep(&s->pts)))

VIVE_MUX_APPLY(vmo_force_init_i, ViveMuxProcessForcedKeyframes, (s->i = 0))

VIVE_MUX_READ(vmo_force_i_below_mux_of_nb_streams, ViveMuxProcessForcedKeyframes, !!(s->i < s->mux->of.nb_streams))

bool vmo_force_match_forced_key_frames(uint64_t state)
{
    ViveMuxProcessForcedKeyframes *s = (ViveMuxProcessForcedKeyframes *)(uintptr_t)state;
    s->ost = s->mux->of.streams[s->i];
    s->forced_keyframes = NULL;
    opt_match_per_stream_str(s->ost, &s->o->forced_key_frames,
                                     s->mux->fc, s->ost->st, &s->forced_keyframes);
    return true;
}

VIVE_MUX_READ(vmo_force_read_ost_type, ViveMuxProcessForcedKeyframes, (uint64_t)(s->ost->type))

VIVE_MUX_READ(vmo_force_has_ost_enc, ViveMuxProcessForcedKeyframes, !!(s->ost->enc))

VIVE_MUX_READ(vmo_force_has_forced_keyframes, ViveMuxProcessForcedKeyframes, !!(s->forced_keyframes))

VIVE_MUX_APPLY(vmo_force_advance_i, ViveMuxProcessForcedKeyframes, (s->i++))

VIVE_MUX_READ(vmo_force_strncmp_expr, ViveMuxProcessForcedKeyframes, !!(strncmp(s->forced_keyframes, "expr:", 5)))

bool vmo_force_expr_parse(uint64_t state)
{
    ViveMuxProcessForcedKeyframes *s = (ViveMuxProcessForcedKeyframes *)(uintptr_t)state;
    s->ret = av_expr_parse(&s->ost->kf.pexpr, s->forced_keyframes + 5,
                                        forced_keyframes_const_names, NULL, NULL, NULL, NULL, 0, NULL);
    return true;
}

VIVE_MUX_READ(vmo_force_read_ret, ViveMuxProcessForcedKeyframes, (uint64_t)(s->ret))

bool vmo_force_log_invalid_force_key_frames_expression(uint64_t state)
{
    ViveMuxProcessForcedKeyframes *s = (ViveMuxProcessForcedKeyframes *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_ERROR,
                           "Invalid force_key_frames expression '%s'\n", s->forced_keyframes + 5);
    return true;
}

bool vmo_force_set_ost_kf_expr_const_values_at(uint64_t state)
{
    ViveMuxProcessForcedKeyframes *s = (ViveMuxProcessForcedKeyframes *)(uintptr_t)state;
    s->ost->kf.expr_const_values[FKF_N]             = 0;
    s->ost->kf.expr_const_values[FKF_N_FORCED]      = 0;
    s->ost->kf.expr_const_values[FKF_PREV_FORCED_N] = NAN;
    s->ost->kf.expr_const_values[FKF_PREV_FORCED_T] = NAN;
    return true;
}

VIVE_MUX_READ(vmo_force_strcmp_source, ViveMuxProcessForcedKeyframes, !!(strcmp(s->forced_keyframes, "source")))

VIVE_MUX_APPLY(vmo_force_set_ost_kf_type, ViveMuxProcessForcedKeyframes, (s->ost->kf.type = KF_FORCE_SOURCE))

VIVE_MUX_READ(vmo_force_strcmp_source_no_drop, ViveMuxProcessForcedKeyframes, !!(strcmp(s->forced_keyframes, "source_no_drop")))

bool vmo_force_log_the_source_no_drop_value_for(uint64_t state)
{
    ViveMuxProcessForcedKeyframes *s = (ViveMuxProcessForcedKeyframes *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_WARNING, "The 'source_no_drop' value for "
                       "-force_key_frames is deprecated, use just 'source'\n");
    s->ost->kf.type = KF_FORCE_SOURCE;
    return true;
}

VIVE_MUX_READ(vmo_force_strcmp_scd_metadata, ViveMuxProcessForcedKeyframes, !!(strcmp(s->forced_keyframes, "scd_metadata")))

VIVE_MUX_APPLY(vmo_force_set_ost_kf_type_2, ViveMuxProcessForcedKeyframes, (s->ost->kf.type = KF_FORCE_SCD_METADATA))

VIVE_MUX_APPLY(vmo_force_parse_forced_key_frames, ViveMuxProcessForcedKeyframes, (s->ret_2 = parse_forced_key_frames(s->ost, &s->ost->kf, s->mux, s->forced_keyframes)))

VIVE_MUX_READ(vmo_force_read_ret_2, ViveMuxProcessForcedKeyframes, (uint64_t)(s->ret_2))
