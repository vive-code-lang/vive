/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "libavutil/iamf.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

static void options(void *obj)
{
    const AVClass *cls = *(const AVClass **)obj;
    const AVOption *opt = NULL;
    printf("%s", cls->class_name);
    while ((opt = av_opt_next(obj, opt))) {
        uint8_t *value = NULL;
        if (opt->type == AV_OPT_TYPE_CONST)
            continue;
        int ret = av_opt_get(obj, opt->name, 0, &value);
        printf(" %s=%d:%s", opt->name, ret, value ? (char *)value : "-");
        av_free(value);
    }
    putchar('\n');
}

static void classes(const AVClass *parent)
{
    const uintptr_t seeds[] = { 0, 1, 2, 3, 4, UINTPTR_MAX };
    for (size_t i = 0; i < sizeof(seeds)/sizeof(*seeds); ++i) {
        void *cursor = (void *)seeds[i];
        const AVClass *cls = av_opt_child_class_iterate(parent, &cursor);
        printf("class %s %"PRIuPTR" %s %"PRIuPTR"\n", parent->class_name,
               seeds[i], cls ? cls->class_name : "-", (uintptr_t)cursor);
    }
}

static void owner_child(void *owner, void *expected)
{
    void *first = av_opt_child_next(owner, NULL);
    printf("child %u %u %u\n", first != NULL, first == expected,
           !first || av_opt_child_next(owner, first) == NULL);
}

static void parameters(void)
{
    const unsigned counts[] = { 0, 1, 3, 17 };
    classes(av_iamf_param_definition_get_class());
    for (int type = -1; type <= 3; ++type) {
        for (size_t j = 0; j < sizeof(counts)/sizeof(*counts); ++j) {
            size_t size = 123;
            AVIAMFParamDefinition *p = av_iamf_param_definition_alloc(type, counts[j], &size);
            printf("parameter %d %u %zu %u\n", type, counts[j], size, p != NULL);
            if (!p) continue;
            printf("layout %u %u %zu %zu %d\n", p->type, p->nb_subblocks,
                   p->subblocks_offset, p->subblock_size, p->av_class == av_iamf_param_definition_get_class());
            options(p);
            for (unsigned k = 0; k < p->nb_subblocks; ++k) {
                void *sub = av_iamf_param_definition_get_subblock(p, k);
                printf("subblock %td ", (uint8_t *)sub - (uint8_t *)p);
                options(sub); /* Class present; AVOption defaults are deliberately unapplied. */
                av_opt_set_int(sub, "subblock_duration", k + 1, 0);
            }
            if (p->nb_subblocks)
                options(av_iamf_param_definition_get_subblock(p, 0));
            av_free(p);
        }
    }
    size_t sentinel = 456;
    av_max_alloc(1);
    AVIAMFParamDefinition *p = av_iamf_param_definition_alloc(AV_IAMF_PARAMETER_DEFINITION_MIX_GAIN,
                                                               UINT_MAX, &sentinel);
    printf("large parameter %u %zu\n", p == NULL, sentinel);
    av_free(p);
    av_max_alloc(INT_MAX);
}

/* An array grow may succeed before the zeroed child fails. Observe the
 * published array separately from its logical length, then retry normally. */
#define ADD_WITH_REFUSALS(Type, owner, member, count, add)                          \
    do {                                                                            \
        av_max_alloc(1);                                                            \
        Type *child = add(owner);                                                   \
        printf("grow refusal %u %u %u\n", !child, (owner)->count, !!(owner)->member);\
        av_max_alloc(sizeof(void *));                                               \
        child = add(owner);                                                         \
        printf("child refusal %u %u %u\n", !child, (owner)->count, !!(owner)->member);\
        av_max_alloc(INT_MAX);                                                      \
        for (unsigned x = 0; x < 2; ++x) {                                         \
            child = add(owner);                                                     \
            if (!child) exit(2);                                                    \
            printf("append %u %u\n", (owner)->count, child == (owner)->member[x]);  \
            options(child);                                                         \
        }                                                                           \
        (owner)->count = UINT_MAX;                                                  \
        printf("full %u\n", add(owner) == NULL);                                    \
        (owner)->count = 2;                                                         \
    } while (0)

int main(void)
{
    parameters();
    classes(av_iamf_audio_element_get_class());
    classes(av_iamf_mix_presentation_get_class());
    av_max_alloc(1);
    AVIAMFAudioElement *audio = av_iamf_audio_element_alloc();
    AVIAMFMixPresentation *mix = av_iamf_mix_presentation_alloc();
    printf("root refusal %u %u\n", audio == NULL, mix == NULL);
    av_iamf_audio_element_free(&audio);
    av_iamf_mix_presentation_free(&mix);
    av_max_alloc(INT_MAX);
    audio = av_iamf_audio_element_alloc();
    mix = av_iamf_mix_presentation_alloc();
    if (!audio || !mix) return 2;
    printf("root class %u %u\n", audio->av_class == av_iamf_audio_element_get_class(),
           mix->av_class == av_iamf_mix_presentation_get_class());
    options(audio);
    options(mix);

    ADD_WITH_REFUSALS(AVIAMFLayer, audio, layers, nb_layers, av_iamf_audio_element_add_layer);
    ADD_WITH_REFUSALS(AVIAMFSubmix, mix, submixes, nb_submixes, av_iamf_mix_presentation_add_submix);
    AVIAMFSubmix *sub = mix->submixes[0];
    classes(sub->av_class);
    ADD_WITH_REFUSALS(AVIAMFSubmixElement, sub, elements, nb_elements, av_iamf_submix_add_element);
    ADD_WITH_REFUSALS(AVIAMFSubmixLayout, sub, layouts, nb_layouts, av_iamf_submix_add_layout);
    AVIAMFSubmixElement *element = sub->elements[0];
    classes(element->av_class);
    owner_child(sub, NULL);
    owner_child(element, NULL);
    audio->demixing_info = av_iamf_param_definition_alloc(AV_IAMF_PARAMETER_DEFINITION_DEMIXING, 1, NULL);
    audio->recon_gain_info = av_iamf_param_definition_alloc(AV_IAMF_PARAMETER_DEFINITION_RECON_GAIN, 2, NULL);
    sub->output_mix_config = av_iamf_param_definition_alloc(AV_IAMF_PARAMETER_DEFINITION_MIX_GAIN, 1, NULL);
    element->element_mix_config = av_iamf_param_definition_alloc(AV_IAMF_PARAMETER_DEFINITION_MIX_GAIN, 3, NULL);
    if (!audio->demixing_info || !audio->recon_gain_info || !sub->output_mix_config || !element->element_mix_config)
        return 2;
    owner_child(sub, sub->output_mix_config);
    owner_child(element, element->element_mix_config);
    if (av_dict_set(&mix->annotations, "en", "presentation", 0) < 0 ||
        av_dict_set(&element->annotations, "fr", "dialogue", 0) < 0 ||
        av_channel_layout_from_string(&sub->layouts[0]->sound_system, "2 channels (FR+FL)") < 0 ||
        av_channel_layout_from_string(&audio->layers[0]->ch_layout, "2 channels (FR+FL)") < 0)
        return 2;
    audio->layers[0]->demixing_matrix = av_malloc_array(3, sizeof(AVRational));
    if (!audio->layers[0]->demixing_matrix) return 2;
    audio->layers[0]->nb_demixing_matrix = 3;
    for (int i = 0; i < 3; ++i)
        audio->layers[0]->demixing_matrix[i] = (AVRational){i, i + 1};
    options(audio->layers[0]);
    options(mix);
    options(element);
    options(sub->layouts[0]);
    av_iamf_audio_element_free(&audio);
    av_iamf_mix_presentation_free(&mix);
    printf("released %u %u\n", !audio, !mix);
    av_iamf_audio_element_free(&audio);
    av_iamf_mix_presentation_free(&mix);
    return ferror(stdout) != 0;
}
