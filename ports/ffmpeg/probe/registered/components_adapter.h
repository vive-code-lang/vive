/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_COMPONENTS_ADAPTER_H
#define VIVE_FFPROBE_COMPONENTS_ADAPTER_H
#include "components_api.h"

static const AVStreamGroup *ff_vive_component_group(uint64_t value)
{ return (const AVStreamGroup *)(uintptr_t)value; }

static void ff_vive_component_rational(AVRational q, uint64_t *num, uint64_t *den)
{ *num = (int64_t)q.num; *den = (int64_t)q.den; }

bool ff_vive_component_child(uint64_t section, uint64_t *id)
{ *id = sections[section].children_ids[0]; return true; }

bool ff_vive_component_open(uint64_t out, uint64_t section, uint64_t data)
{
    avtext_print_section_header(ff_vive_field_context(out), (const void *)(uintptr_t)data, section);
    return true;
}

bool ff_vive_component_labeled(uint64_t out, uint64_t section, const uint8_t *label, size_t label_size)
{ avtext_print_section_header(ff_vive_field_context(out), label, section); return true; }

bool ff_vive_component_close(uint64_t out)
{ avtext_print_section_footer(ff_vive_field_context(out)); return true; }

bool ff_vive_component_grid(uint64_t group, uint64_t *count, uint64_t *coded_width, uint64_t *coded_height,
                            uint64_t *x, uint64_t *y, uint64_t *width, uint64_t *height)
{
    const AVStreamGroupTileGrid *g = ff_vive_component_group(group)->params.tile_grid;
    *count = g->nb_tiles;
    *coded_width = g->coded_width; *coded_height = g->coded_height;
    *x = (int64_t)g->horizontal_offset; *y = (int64_t)g->vertical_offset;
    *width = g->width; *height = g->height;
    return true;
}

bool ff_vive_component_offset(uint64_t group, uint64_t i, uint64_t *stream, uint64_t *x, uint64_t *y)
{
    const AVStreamGroupTileGrid *g = ff_vive_component_group(group)->params.tile_grid;
    *stream = g->offsets[i].idx;
    *x = (int64_t)g->offsets[i].horizontal; *y = (int64_t)g->offsets[i].vertical;
    return true;
}

bool ff_vive_component_definition(uint64_t ptr, uint64_t *count, uint64_t *type, uint64_t *id,
                                  uint64_t *rate, uint64_t *duration, uint64_t *constant)
{
    const AVIAMFParamDefinition *p = (const AVIAMFParamDefinition *)(uintptr_t)ptr;
    *count = p->nb_subblocks; *type = p->type; *id = p->parameter_id; *rate = p->parameter_rate;
    *duration = p->duration; *constant = p->constant_subblock_duration;
    return true;
}

bool ff_vive_component_subblock(uint64_t ptr, uint64_t i, uint64_t *block)
{
    *block = (uintptr_t)av_iamf_param_definition_get_subblock((const AVIAMFParamDefinition *)(uintptr_t)ptr, i);
    return true;
}

bool ff_vive_component_gain(uint64_t ptr, uint64_t *duration, uint64_t *animation,
                            uint64_t *sn, uint64_t *sd, uint64_t *en, uint64_t *ed,
                            uint64_t *cn, uint64_t *cd, uint64_t *rn, uint64_t *rd)
{
    const AVIAMFMixGain *g = (const AVIAMFMixGain *)(uintptr_t)ptr;
    *duration = g->subblock_duration; *animation = g->animation_type;
    ff_vive_component_rational(g->start_point_value, sn, sd);
    ff_vive_component_rational(g->end_point_value, en, ed);
    ff_vive_component_rational(g->control_point_value, cn, cd);
    ff_vive_component_rational(g->control_point_relative_time, rn, rd);
    return true;
}

bool ff_vive_component_demix(uint64_t ptr, uint64_t *duration, uint64_t *mode)
{
    const AVIAMFDemixingInfo *d = (const AVIAMFDemixingInfo *)(uintptr_t)ptr;
    *duration = d->subblock_duration; *mode = d->dmixp_mode;
    return true;
}

bool ff_vive_component_recon(uint64_t ptr, uint64_t *duration)
{ *duration = ((const AVIAMFReconGain *)(uintptr_t)ptr)->subblock_duration; return true; }

bool ff_vive_component_audio_element(uint64_t group, uint64_t *count, uint64_t *type, uint64_t *w,
                                     uint64_t *demixing, uint64_t *reconstruction)
{
    const AVIAMFAudioElement *e = ff_vive_component_group(group)->params.iamf_audio_element;
    *count = e->nb_layers; *type = e->audio_element_type; *w = e->default_w;
    *demixing = (uintptr_t)e->demixing_info; *reconstruction = (uintptr_t)e->recon_gain_info;
    return true;
}

bool ff_vive_component_layer(uint64_t group, uint64_t i, uint64_t *ptr, uint64_t *layout)
{
    const AVIAMFLayer *l = ff_vive_component_group(group)->params.iamf_audio_element->layers[i];
    *ptr = (uintptr_t)l; *layout = (uintptr_t)&l->ch_layout;
    return true;
}

bool ff_vive_component_layer_gain(uint64_t ptr, uint64_t *flags, uint64_t *num, uint64_t *den)
{
    const AVIAMFLayer *l = (const AVIAMFLayer *)(uintptr_t)ptr;
    *flags = l->output_gain_flags; ff_vive_component_rational(l->output_gain, num, den);
    return true;
}

bool ff_vive_component_ambisonics(uint64_t ptr, uint64_t *mode)
{ *mode = ((const AVIAMFLayer *)(uintptr_t)ptr)->ambisonics_mode; return true; }

bool ff_vive_component_matrix_size(uint64_t ptr, uint64_t *count)
{ *count = ((const AVIAMFLayer *)(uintptr_t)ptr)->nb_demixing_matrix; return true; }

bool ff_vive_component_matrix_value(uint64_t ptr, uint64_t i, uint64_t *num, uint64_t *den)
{ ff_vive_component_rational(((const AVIAMFLayer *)(uintptr_t)ptr)->demixing_matrix[i], num, den); return true; }

bool ff_vive_component_matrix_start(uint64_t buffer)
{ av_bprint_clear((AVBPrint *)(uintptr_t)buffer); return true; }

bool ff_vive_component_matrix_space(uint64_t buffer)
{ av_bprint_chars((AVBPrint *)(uintptr_t)buffer, ' ', 1); return true; }

bool ff_vive_component_matrix_ratio(uint64_t buffer, uint64_t num, uint64_t den)
{ av_bprintf((AVBPrint *)(uintptr_t)buffer, "%d/%d", (int)num, (int)den); return true; }

bool ff_vive_component_matrix_text(uint64_t buffer, uint64_t *address)
{ *address = (uintptr_t)((AVBPrint *)(uintptr_t)buffer)->str; return true; }

bool ff_vive_component_layout_text(uint64_t out, const uint8_t *key, size_t key_size, uint64_t ptr)
{
    char layout[128];
    av_channel_layout_describe((const AVChannelLayout *)(uintptr_t)ptr, layout, sizeof(layout));
    avtext_print_string(ff_vive_field_context(out), (const char *)key, layout, 0);
    return true;
}

bool ff_vive_component_presentation(uint64_t group, uint64_t *count, uint64_t *annotations)
{
    const AVIAMFMixPresentation *m = ff_vive_component_group(group)->params.iamf_mix_presentation;
    *count = m->nb_submixes; *annotations = (uintptr_t)m->annotations;
    return true;
}

bool ff_vive_component_submix_at(uint64_t group, uint64_t i, uint64_t *submix)
{ *submix = (uintptr_t)ff_vive_component_group(group)->params.iamf_mix_presentation->submixes[i]; return true; }

bool ff_vive_component_submix_info(uint64_t ptr, uint64_t *els, uint64_t *layouts, uint64_t *num,
                                   uint64_t *den, uint64_t *output)
{
    const AVIAMFSubmix *s = (const AVIAMFSubmix *)(uintptr_t)ptr;
    *els = s->nb_elements; *layouts = s->nb_layouts; *output = (uintptr_t)s->output_mix_config;
    ff_vive_component_rational(s->default_mix_gain, num, den);
    return true;
}

bool ff_vive_component_element_info(uint64_t ptr, uint64_t i, uint64_t *id, uint64_t *num, uint64_t *den,
                                    uint64_t *mode, uint64_t *annotations, uint64_t *config)
{
    const AVIAMFSubmixElement *e = ((const AVIAMFSubmix *)(uintptr_t)ptr)->elements[i];
    *id = e->audio_element_id; *mode = e->headphones_rendering_mode;
    *annotations = (uintptr_t)e->annotations; *config = (uintptr_t)e->element_mix_config;
    ff_vive_component_rational(e->default_mix_gain, num, den);
    return true;
}

bool ff_vive_component_layout_info(uint64_t ptr, uint64_t i, uint64_t *system, uint64_t *in, uint64_t *id,
                                   uint64_t *dn, uint64_t *dd, uint64_t *tn, uint64_t *td,
                                   uint64_t *cn, uint64_t *cd, uint64_t *an, uint64_t *ad)
{
    const AVIAMFSubmixLayout *l = ((const AVIAMFSubmix *)(uintptr_t)ptr)->layouts[i];
    *system = (uintptr_t)&l->sound_system;
    ff_vive_component_rational(l->integrated_loudness, in, id);
    ff_vive_component_rational(l->digital_peak, dn, dd);
    ff_vive_component_rational(l->true_peak, tn, td);
    ff_vive_component_rational(l->dialogue_anchored_loudness, cn, cd);
    ff_vive_component_rational(l->album_anchored_loudness, an, ad);
    return true;
}

bool ff_vive_component_next_annotation(uint64_t dict, uint64_t prev, uint64_t *entry, uint64_t *key, uint64_t *value)
{
    const AVDictionaryEntry *e = av_dict_iterate((const AVDictionary *)(uintptr_t)dict,
                                                 (const AVDictionaryEntry *)(uintptr_t)prev);
    *entry = (uintptr_t)e;
    *key = e ? (uintptr_t)e->key : 0;
    *value = e ? (uintptr_t)e->value : 0;
    return true;
}

bool ff_vive_component_annotation(uint64_t out, uint64_t key, uint64_t value)
{ avtext_print_string(ff_vive_field_context(out), (const char *)(uintptr_t)key, (const char *)(uintptr_t)value, 0); return true; }
#endif
