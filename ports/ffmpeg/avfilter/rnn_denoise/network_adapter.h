/* SPDX-License-Identifier: BSD-2-Clause */
#ifndef FF_VIVE_ARNNDN_NETWORK_ADAPTER_H
#define FF_VIVE_ARNNDN_NETWORK_ADAPTER_H
#include "rn_network.h"

static void vive_arnndn_compute_network(AudioRNNContext *s, RNNState *rnn,
                                        float *gains, float *vad, const float *features)
{
    const RNNModel *m = rnn->model;
#define RN_GEOMETRY(l) { (l)->nb_inputs, (l)->nb_neurons, (l)->activation }
    const uint32_t shapes[][3] = {
        RN_GEOMETRY(m->input_dense), RN_GEOMETRY(m->vad_gru), RN_GEOMETRY(m->vad_output),
        RN_GEOMETRY(m->noise_gru), RN_GEOMETRY(m->denoise_gru), RN_GEOMETRY(m->denoise_output),
    };
#undef RN_GEOMETRY
    LOCAL_ALIGNED_32(float, workspace, [7 * MAX_NEURONS]);
    /* FloatDSP may read a full four-element block at the end of a layer.
       The file model supplies zero-padded weights for those lanes. */
    memset(workspace, 0, 7 * MAX_NEURONS * sizeof(float));

#define RN_READ(p, n) ((const uint8_t *)(p)), ((size_t)(n) * sizeof(float))
#define RN_WRITE(p, n) ((uint8_t *)(p)), ((size_t)(n) * sizeof(float))
#define RN_DENSE(l) RN_READ((l)->bias, (l)->nb_neurons), \
                    RN_READ((l)->input_weights, (l)->nb_inputs * (l)->nb_neurons)
#define RN_GRU(l) RN_READ((l)->bias, 3 * (l)->nb_neurons), \
                  RN_READ((l)->input_weights, 3 * FFALIGN((l)->nb_inputs, 4) * FFALIGN((l)->nb_neurons, 4)), \
                  RN_READ((l)->recurrent_weights, 3 * FFALIGN((l)->nb_neurons, 4) * FFALIGN((l)->nb_neurons, 4))

    av_assert0(vive_arnndn_network(
        (const uint8_t *)shapes, sizeof(shapes), RN_DENSE(m->input_dense), RN_GRU(m->vad_gru),
        RN_DENSE(m->vad_output), RN_GRU(m->noise_gru), RN_GRU(m->denoise_gru),
        RN_DENSE(m->denoise_output), RN_READ(features, NB_FEATURES),
        RN_WRITE(rnn->vad_gru_state, FFALIGN(m->vad_gru_size, 16)),
        RN_WRITE(rnn->noise_gru_state, FFALIGN(m->noise_gru_size, 16)),
        RN_WRITE(rnn->denoise_gru_state, FFALIGN(m->denoise_gru_size, 16)),
        RN_WRITE(gains, NB_BANDS), RN_WRITE(vad, 1), RN_WRITE(workspace, 7 * MAX_NEURONS),
        s->vive_float_features, HAVE_BIGENDIAN));
#undef RN_GRU
#undef RN_DENSE
#undef RN_WRITE
#undef RN_READ
}
#endif
