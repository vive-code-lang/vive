/* SPDX-License-Identifier: BSD-2-Clause; see COPYING.rnnoise. */
#include "rnn_denoise.h"

enum { INPUT_DENSE, VAD_GRU, NOISE_GRU, DENOISE_GRU, DENOISE_OUTPUT, VAD_OUTPUT };
enum { INPUT_WEIGHTS, RECURRENT_WEIGHTS, BIAS };

typedef struct RNNFileModel {
    RNNModel model;
    union { DenseLayer dense; GRULayer gru; } layer[6];
    float *weights[6][3];
} RNNFileModel;

static RNNFileModel *vrn_model(uint64_t raw)
{
    return (RNNFileModel *)(uintptr_t)raw;
}
static bool vrn_recurrent(unsigned index)
{
    return index == VAD_GRU || index == NOISE_GRU || index == DENOISE_GRU;
}
bool vrn_model_get(uint64_t raw, uint64_t *out)
{
    *out = fgetc((FILE *)(uintptr_t)raw);
    return true;
}
bool vrn_model_unget(uint64_t raw, uint64_t c)
{
    ungetc((int)c, (FILE *)(uintptr_t)raw);
    return true;
}
bool vrn_model_new(uint64_t *out)
{
    RNNFileModel *s = av_calloc(1, sizeof(*s));
    if (!s) return false;
    s->model.input_dense = &s->layer[INPUT_DENSE].dense;
    s->model.vad_gru = &s->layer[VAD_GRU].gru;
    s->model.noise_gru = &s->layer[NOISE_GRU].gru;
    s->model.denoise_gru = &s->layer[DENOISE_GRU].gru;
    s->model.denoise_output = &s->layer[DENOISE_OUTPUT].dense;
    s->model.vad_output = &s->layer[VAD_OUTPUT].dense;
    *out = (uintptr_t)s;
    return true;
}
bool vrn_layer_put(uint64_t raw, uint64_t i, uint64_t inputs, uint64_t neurons, uint64_t activation)
{
    RNNFileModel *s = vrn_model(raw);
    int *sizes[] = { &s->model.input_dense_size, &s->model.vad_gru_size,
                     &s->model.noise_gru_size, &s->model.denoise_gru_size,
                     &s->model.denoise_output_size, &s->model.vad_output_size };
    *sizes[i] = neurons;
    if (vrn_recurrent(i)) {
        GRULayer *l = &s->layer[i].gru;
        l->nb_inputs = inputs; l->nb_neurons = neurons; l->activation = activation;
    } else {
        DenseLayer *l = &s->layer[i].dense;
        l->nb_inputs = inputs; l->nb_neurons = neurons; l->activation = activation;
    }
    return true;
}
bool vrn_weights_new(uint64_t raw, uint64_t i, uint64_t kind, uint64_t count)
{
    RNNFileModel *s = vrn_model(raw);
    float *values = av_calloc(count, sizeof(*values));
    if (!values) return false;
    s->weights[i][kind] = values;
    if (vrn_recurrent(i)) {
        GRULayer *l = &s->layer[i].gru;
        const float **fields[] = { &l->input_weights, &l->recurrent_weights, &l->bias };
        *fields[kind] = values;
    } else {
        DenseLayer *l = &s->layer[i].dense;
        if (kind == INPUT_WEIGHTS) l->input_weights = values;
        else l->bias = values;
    }
    return true;
}
bool vrn_weight_put(uint64_t raw, uint64_t layer, uint64_t kind, uint64_t index, uint64_t bits)
{
    uint32_t payload = bits;
    memcpy(&vrn_model(raw)->weights[layer][kind][index], &payload, sizeof(payload));
    return true;
}
bool vrn_weights_free(uint64_t raw, uint64_t index, uint64_t kind)
{
    av_freep(&vrn_model(raw)->weights[index][kind]);
    return true;
}
bool vrn_model_free(uint64_t raw)
{
    av_free((void *)(uintptr_t)raw);
    return true;
}
static void rnnoise_model_free(RNNModel *model)
{
    if (model) vive_rnnoise_model_release((uintptr_t)model);
}
static int rnnoise_model_from_file(FILE *file, RNNModel **out)
{
    uint64_t model, code;
    if (!vive_rnnoise_model_read((uintptr_t)file, AVERROR_INVALIDDATA, AVERROR(EINVAL),
                                 AVERROR(ENOMEM), &model, &code)) return AVERROR_BUG;
    if (!code) *out = (RNNModel *)(uintptr_t)model;
    return (int)(int64_t)code;
}
