/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

#include "mux_open_accessors.h"

VIVE_MUX_APPLY(vmo_exact_dict_get, ViveMuxCheckOptBitexact, (s->e = av_dict_get(s->opts, s->opt_name, NULL, 0)))

VIVE_MUX_READ(vmo_exact_has_e, ViveMuxCheckOptBitexact, !!(s->e))

bool vmo_exact_opt_find(uint64_t state)
{
    ViveMuxCheckOptBitexact *s = (ViveMuxCheckOptBitexact *)(uintptr_t)state;
    s->o = av_opt_find(s->ctx, s->opt_name, NULL, 0, 0);
    s->val = 0;
    return true;
}

VIVE_MUX_READ(vmo_exact_has_o, ViveMuxCheckOptBitexact, !!(s->o))

VIVE_MUX_APPLY(vmo_exact_opt_eval_flags, ViveMuxCheckOptBitexact, (av_opt_eval_flags(s->ctx, s->o, s->e->value, &s->val)))

VIVE_MUX_READ(vmo_exact_read_val_flag, ViveMuxCheckOptBitexact, (uint64_t)(!!(s->val & s->flag)))

VIVE_MUX_READ(vmo_line_avio_r8, ViveMuxGetLine, !!(s->c = avio_r8(s->s)))

VIVE_MUX_READ(vmo_line_read_c, ViveMuxGetLine, (uint64_t)(s->c))

VIVE_MUX_APPLY(vmo_line_bprint_chars, ViveMuxGetLine, (av_bprint_chars(s->bprint, s->c, 1)))

VIVE_MUX_READ(vmo_line_bprint_is_complete, ViveMuxGetLine, !!(av_bprint_is_complete(s->bprint)))

VIVE_MUX_READ(vmo_line_read_bprint_str, ViveMuxGetLine, (uint64_t)(s->bprint->str))

bool vmo_preset_getenv_utf8(uint64_t state)
{
    ViveMuxGetPresetFile2 *s = (ViveMuxGetPresetFile2 *)(uintptr_t)state;
    s->ret = -1;
    s->env_avconv_datadir = getenv_utf8("AVCONV_DATADIR");
    s->env_home = getenv_utf8("HOME");
    {
        const char *initial[3] = { s->env_avconv_datadir,
                                s->env_home,
                                AVCONV_DATADIR,
                                };
        memcpy(s->base, initial, sizeof(s->base));
    }
    return true;
}

VIVE_MUX_APPLY(vmo_preset_set_i, ViveMuxGetPresetFile2, (s->i = 0))

VIVE_MUX_READ(vmo_preset_i_below_ff_array_elems, ViveMuxGetPresetFile2, !!(s->i < FF_ARRAY_ELEMS(s->base)))

VIVE_MUX_READ(vmo_preset_read_ret, ViveMuxGetPresetFile2, (uint64_t)(s->ret))

VIVE_MUX_READ(vmo_preset_base_at, ViveMuxGetPresetFile2, !!(s->base[s->i]))

VIVE_MUX_APPLY(vmo_preset_advance_i, ViveMuxGetPresetFile2, (s->i++))

VIVE_MUX_READ(vmo_preset_has_codec_name, ViveMuxGetPresetFile2, !!(s->codec_name))

bool vmo_preset_snprintf(uint64_t state)
{
    ViveMuxGetPresetFile2 *s = (ViveMuxGetPresetFile2 *)(uintptr_t)state;
    snprintf(s->filename, sizeof(s->filename), "%s%s/%s-%s.avpreset", s->base[s->i],
                         s->i != 1 ? "" : "/.avconv", s->codec_name, s->preset_name);
    s->ret = avio_open2(s->s, s->filename, AVIO_FLAG_READ, &int_cb, NULL);
    return true;
}

bool vmo_preset_snprintf_2(uint64_t state)
{
    ViveMuxGetPresetFile2 *s = (ViveMuxGetPresetFile2 *)(uintptr_t)state;
    snprintf(s->filename, sizeof(s->filename), "%s%s/%s.avpreset", s->base[s->i],
                         s->i != 1 ? "" : "/.avconv", s->preset_name);
    s->ret = avio_open2(s->s, s->filename, AVIO_FLAG_READ, &int_cb, NULL);
    return true;
}

bool vmo_preset_freeenv_utf8(uint64_t state)
{
    ViveMuxGetPresetFile2 *s = (ViveMuxGetPresetFile2 *)(uintptr_t)state;
    freeenv_utf8(s->env_home);
    freeenv_utf8(s->env_avconv_datadir);
    return true;
}

bool vmo_streamalloc_get_media_type_string(uint64_t state)
{
    ViveMuxMuxStreamAlloc *s = (ViveMuxMuxStreamAlloc *)(uintptr_t)state;
    s->type_str = av_get_media_type_string(s->type);
    s->ms = allocate_array_elem(&s->mux->of.streams, sizeof(*s->ms), &s->mux->of.nb_streams);
    return true;
}

VIVE_MUX_READ(vmo_streamalloc_has_ms, ViveMuxMuxStreamAlloc, !!(s->ms))

bool vmo_streamalloc_set_ms_ost_file(uint64_t state)
{
    ViveMuxMuxStreamAlloc *s = (ViveMuxMuxStreamAlloc *)(uintptr_t)state;
    s->ms->ost.file       = &s->mux->of;
    s->ms->ost.index      = s->mux->of.nb_streams - 1;
    s->ms->ost.type       = s->type;
    s->ms->ost.class = &output_stream_class;
    s->ms->sch_idx     = -1;
    s->ms->sch_idx_enc = -1;
    snprintf(s->ms->log_name, sizeof(s->ms->log_name), "%cost#%d:%d",
                 s->type_str ? *s->type_str : '?', s->mux->of.index, s->ms->ost.index);
    return true;
}

VIVE_MUX_READ(vmo_streamalloc_read_ms, ViveMuxMuxStreamAlloc, (uintptr_t)(s->ms))

VIVE_MUX_APPLY(vmo_filealloc_allocate_array_elem, ViveMuxMuxAlloc, (s->mux = allocate_array_elem(&output_files, sizeof(*s->mux), &nb_output_files)))

VIVE_MUX_READ(vmo_filealloc_has_mux, ViveMuxMuxAlloc, !!(s->mux))

bool vmo_filealloc_set_mux_of_class(uint64_t state)
{
    ViveMuxMuxAlloc *s = (ViveMuxMuxAlloc *)(uintptr_t)state;
    s->mux->of.class = &output_file_class;
    s->mux->of.index = nb_output_files - 1;
    snprintf(s->mux->log_name, sizeof(s->mux->log_name), "out#%d", s->mux->of.index);
    return true;
}

VIVE_MUX_READ(vmo_filealloc_read_mux, ViveMuxMuxAlloc, (uintptr_t)(s->mux))
