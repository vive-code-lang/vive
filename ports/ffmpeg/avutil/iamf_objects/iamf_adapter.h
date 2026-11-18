/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <string.h>
#include "vive_iamf_objects.h"

static const AVClass param_definition_class, mix_gain_class, demixing_info_class, recon_gain_class;
static const AVClass audio_element_class, layer_class, mix_presentation_class, submix_class, element_class, layout_class;

#define FF_IAMF_WORD(p) ((uint64_t)(uintptr_t)(p))
#define FF_IAMF_PTR(p) ((void *)(uintptr_t)(p))

bool ff_vive_iamf_pointer(uint64_t base, uint64_t index, uint64_t *pointer)
{
    void *p;
    memcpy(&p, (const uint8_t *)FF_IAMF_PTR(base) + index * sizeof(p), sizeof(p));
    *pointer = FF_IAMF_WORD(p);
    return true;
}
bool ff_vive_iamf_set_pointer(uint64_t base, uint64_t index, uint64_t pointer)
{
    void *p = FF_IAMF_PTR(pointer);
    memcpy((uint8_t *)FF_IAMF_PTR(base) + index * sizeof(p), &p, sizeof(p));
    return true;
}
bool ff_vive_iamf_field(uint64_t object, uint64_t offset, uint64_t *pointer)
{
    return ff_vive_iamf_pointer(object + offset, 0, pointer);
}
bool ff_vive_iamf_allocate(uint64_t size, uint64_t *object)
{
    *object = FF_IAMF_WORD(av_mallocz(size));
    return true;
}
bool ff_vive_iamf_defaults(uint64_t object)
{
    av_opt_set_defaults(FF_IAMF_PTR(object));
    return true;
}
bool ff_vive_iamf_count(uint64_t field, uint64_t *count)
{
    *count = *(const unsigned *)FF_IAMF_PTR(field);
    return true;
}
bool ff_vive_iamf_set_count(uint64_t field, uint64_t count)
{
    *(unsigned *)FF_IAMF_PTR(field) = (unsigned)count;
    return true;
}
bool ff_vive_iamf_grow(uint64_t list, uint64_t count, uint64_t *next)
{
    *next = FF_IAMF_WORD(av_realloc_array(FF_IAMF_PTR(list), count, sizeof(void *)));
    return true;
}
bool ff_vive_iamf_define(uint64_t object, uint64_t type, uint64_t count, uint64_t offset, uint64_t size)
{
    AVIAMFParamDefinition *definition = FF_IAMF_PTR(object);
    definition->type = (enum AVIAMFParamDefinitionType)type;
    definition->nb_subblocks = count;
    definition->subblocks_offset = offset;
    definition->subblock_size = size;
    return true;
}
bool ff_vive_iamf_set_size(uint64_t field, uint64_t size)
{
    *(size_t *)FF_IAMF_PTR(field) = size;
    return true;
}
bool ff_vive_iamf_drop_options(uint64_t object)
{
    av_opt_free(FF_IAMF_PTR(object));
    return true;
}
bool ff_vive_iamf_release(uint64_t pointer)
{
    av_free(FF_IAMF_PTR(pointer));
    return true;
}
bool ff_vive_iamf_release_slot(uint64_t slot)
{
    av_freep(FF_IAMF_PTR(slot));
    return true;
}
bool ff_vive_iamf_audio_edges(uint64_t object, uint64_t *layers, uint64_t *count, uint64_t *demix, uint64_t *recon)
{
    const AVIAMFAudioElement *audio = FF_IAMF_PTR(object);
    *layers = FF_IAMF_WORD(audio->layers); *count = audio->nb_layers;
    *demix = FF_IAMF_WORD(audio->demixing_info); *recon = FF_IAMF_WORD(audio->recon_gain_info);
    return true;
}
bool ff_vive_iamf_mix_edges(uint64_t object, uint64_t *submixes, uint64_t *count)
{
    const AVIAMFMixPresentation *mix = FF_IAMF_PTR(object);
    *submixes = FF_IAMF_WORD(mix->submixes); *count = mix->nb_submixes;
    return true;
}
bool ff_vive_iamf_submix_edges(uint64_t object, uint64_t *elements, uint64_t *n_elements,
                               uint64_t *layouts, uint64_t *n_layouts, uint64_t *gain)
{
    const AVIAMFSubmix *sub = FF_IAMF_PTR(object);
    *elements = FF_IAMF_WORD(sub->elements); *n_elements = sub->nb_elements;
    *layouts = FF_IAMF_WORD(sub->layouts); *n_layouts = sub->nb_layouts;
    *gain = FF_IAMF_WORD(sub->output_mix_config);
    return true;
}

typedef struct FFViveIAMFBlock {
    size_t offset, stride;
    const AVClass *cls;
} FFViveIAMFBlock;

#define FF_IAMF_BLOCK(type, cls) { offsetof(struct { AVIAMFParamDefinition header; type block; }, block), sizeof(type), &(cls) }
static const FFViveIAMFBlock ff_iamf_blocks[] = {
    [AV_IAMF_PARAMETER_DEFINITION_MIX_GAIN]   = FF_IAMF_BLOCK(AVIAMFMixGain, mix_gain_class),
    [AV_IAMF_PARAMETER_DEFINITION_DEMIXING]   = FF_IAMF_BLOCK(AVIAMFDemixingInfo, demixing_info_class),
    [AV_IAMF_PARAMETER_DEFINITION_RECON_GAIN] = FF_IAMF_BLOCK(AVIAMFReconGain, recon_gain_class),
};
#undef FF_IAMF_BLOCK

bool ff_vive_iamf_block_layout(uint64_t type, uint64_t *offset, uint64_t *stride, uint64_t *cls)
{
    const FFViveIAMFBlock *layout = &ff_iamf_blocks[type];
    *offset = layout->offset; *stride = layout->stride; *cls = FF_IAMF_WORD(layout->cls);
    return true;
}
AVIAMFParamDefinition *av_iamf_param_definition_alloc(enum AVIAMFParamDefinitionType type,
                                                      unsigned count, size_t *size)
{
    uint64_t result;
    if (!vive_ff_iamf_parameter((unsigned)type, FF_ARRAY_ELEMS(ff_iamf_blocks), count,
                                SIZE_MAX, FF_IAMF_WORD(&param_definition_class), FF_IAMF_WORD(size), &result))
        return NULL;
    return FF_IAMF_PTR(result);
}

static void *ff_iamf_root(size_t size, const AVClass *cls)
{
    uint64_t object;
    return vive_ff_iamf_new_root(size, FF_IAMF_WORD(cls), &object) ? FF_IAMF_PTR(object) : NULL;
}
static void *ff_iamf_append(void *array, unsigned *count, size_t size, const AVClass *cls)
{
    uint64_t object;
    return vive_ff_iamf_add_child(FF_IAMF_WORD(array), FF_IAMF_WORD(count), size,
                                  FF_IAMF_WORD(cls), &object) ? FF_IAMF_PTR(object) : NULL;
}
AVIAMFAudioElement *av_iamf_audio_element_alloc(void)
{
    return ff_iamf_root(sizeof(AVIAMFAudioElement), &audio_element_class);
}
AVIAMFMixPresentation *av_iamf_mix_presentation_alloc(void)
{
    return ff_iamf_root(sizeof(AVIAMFMixPresentation), &mix_presentation_class);
}
AVIAMFLayer *av_iamf_audio_element_add_layer(AVIAMFAudioElement *audio)
{
    return ff_iamf_append(&audio->layers, &audio->nb_layers, sizeof(**audio->layers), &layer_class);
}
AVIAMFSubmix *av_iamf_mix_presentation_add_submix(AVIAMFMixPresentation *mix)
{
    return ff_iamf_append(&mix->submixes, &mix->nb_submixes, sizeof(**mix->submixes), &submix_class);
}
AVIAMFSubmixElement *av_iamf_submix_add_element(AVIAMFSubmix *sub)
{
    return ff_iamf_append(&sub->elements, &sub->nb_elements, sizeof(**sub->elements), &element_class);
}
AVIAMFSubmixLayout *av_iamf_submix_add_layout(AVIAMFSubmix *sub)
{
    return ff_iamf_append(&sub->layouts, &sub->nb_layouts, sizeof(**sub->layouts), &layout_class);
}
void av_iamf_audio_element_free(AVIAMFAudioElement **audio)
{
    vive_ff_iamf_drop_audio(FF_IAMF_WORD(audio), offsetof(AVIAMFLayer, demixing_matrix));
}
void av_iamf_mix_presentation_free(AVIAMFMixPresentation **mix)
{
    vive_ff_iamf_drop_mix(FF_IAMF_WORD(mix), offsetof(AVIAMFSubmixElement, element_mix_config));
}

static const AVClass *ff_iamf_next_class(void **opaque, const AVClass *const *classes,
                                         unsigned count, bool repeat)
{
    uint64_t selected, next;
    if (!vive_ff_iamf_class_step(FF_IAMF_WORD(*opaque), count, repeat, &selected, &next) || !selected)
        return NULL;
    *opaque = FF_IAMF_PTR(next);
    return classes[selected - 1];
}
static const AVClass *param_definition_child_iterate(void **opaque)
{
    static const AVClass *const classes[] = {&mix_gain_class, &demixing_info_class, &recon_gain_class};
    return ff_iamf_next_class(opaque, classes, FF_ARRAY_ELEMS(classes), false);
}
static const AVClass *submix_presentation_child_iterate(void **opaque)
{
    static const AVClass *const classes[] = {&element_class, &layout_class, &param_definition_class};
    return ff_iamf_next_class(opaque, classes, FF_ARRAY_ELEMS(classes), false);
}
static const AVClass *audio_element_child_iterate(void **opaque)
{
    const AVClass *cls = &layer_class;
    return ff_iamf_next_class(opaque, &cls, 1, true);
}
static const AVClass *submix_element_child_iterate(void **opaque)
{
    const AVClass *cls = &param_definition_class;
    return ff_iamf_next_class(opaque, &cls, 1, true);
}
static const AVClass *mix_presentation_child_iterate(void **opaque)
{
    const AVClass *cls = &submix_class;
    return ff_iamf_next_class(opaque, &cls, 1, true);
}
static void *ff_iamf_parameter_child(void *object, void *previous, size_t offset)
{
    uint64_t next;
    return vive_ff_iamf_get_child(FF_IAMF_WORD(object), FF_IAMF_WORD(previous), offset, &next) ? FF_IAMF_PTR(next) : NULL;
}
static void *submix_element_child_next(void *object, void *previous)
{
    return ff_iamf_parameter_child(object, previous, offsetof(AVIAMFSubmixElement, element_mix_config));
}
static void *submix_presentation_child_next(void *object, void *previous)
{
    return ff_iamf_parameter_child(object, previous, offsetof(AVIAMFSubmix, output_mix_config));
}
#undef FF_IAMF_WORD
#undef FF_IAMF_PTR
