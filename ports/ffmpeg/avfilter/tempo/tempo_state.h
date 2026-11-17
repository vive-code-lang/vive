/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The checked scheduler sends these buffer IDs to its native adapters.
 * Fragment samples, transform input and spectra each occupy two slots. */
enum TempoBufferId {
    VTP_RING, VTP_HANN, VTP_FRAGMENT, VTP_MONO = 4, VTP_SPECTRUM = 6,
    VTP_CROSS_SPECTRUM = 8, VTP_CORRELATION, VTP_BUFFER_COUNT,
    VTP_INPUT = VTP_BUFFER_COUNT, VTP_OUTPUT,
};

typedef struct TempoBuffer {
    uint8_t *data;
    size_t bytes;
} TempoBuffer;

typedef struct ATempoContext {
    const AVClass *class;
    double tempo;
    uint8_t state[20 * sizeof(uint64_t)];
    TempoBuffer buffer[VTP_BUFFER_COUNT];
    AVTXContext *plan[2];
    av_tx_fn transform[2];
    AVFrame *output;
} ATempoContext;
