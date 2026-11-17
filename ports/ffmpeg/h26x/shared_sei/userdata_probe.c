/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "config_components.h"
#include "libavcodec/atsc_a53.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/dynamic_hdr_vivid.h"
#include "libavcodec/h2645_sei.h"
#include "libavutil/hdr_dynamic_metadata.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

typedef struct FFViveSEIMessage {
    H2645SEI *sei;
    enum AVCodecID codec;
    GetBitContext *bits;
    GetByteContext *bytes;
    void *logctx;
} FFViveSEIMessage;

#include "userdata_adapter.h"
bool vive_common_sei_userdata(const uint8_t *, size_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t *);

static int equal_buffer(const AVBufferRef *a, const AVBufferRef *b)
{
    if (!a || !b)
        return a == b;
    return a->size == b->size && !memcmp(a->data, b->data, a->size);
}

static int equal_state(const H2645SEI *a, const H2645SEI *b)
{
    const H2645SEIUnregistered *u = &a->unregistered, *v = &b->unregistered;
    if (a->afd.present != b->afd.present ||
        a->afd.active_format_description != b->afd.active_format_description ||
        !equal_buffer(a->a53_caption.buf_ref, b->a53_caption.buf_ref) ||
        !equal_buffer(a->lcevc.info, b->lcevc.info) ||
        !equal_buffer(a->dynamic_hdr_plus.info, b->dynamic_hdr_plus.info) ||
        !equal_buffer(a->dynamic_hdr_vivid.info, b->dynamic_hdr_vivid.info) ||
        a->aom_film_grain.enable != b->aom_film_grain.enable ||
        !!u->buf_ref != !!v->buf_ref || u->nb_buf_ref != v->nb_buf_ref ||
        u->x264_build != v->x264_build)
        return 0;
    for (unsigned i = 0; i < u->nb_buf_ref; i++)
        if (!equal_buffer(u->buf_ref[i], v->buf_ref[i]) ||
            u->buf_ref[i]->data[u->buf_ref[i]->size] != v->buf_ref[i]->data[v->buf_ref[i]->size])
            return 0;
    for (unsigned i = 0; i < 8; i++)
        if (!equal_buffer(a->aom_film_grain.sets[i], b->aom_film_grain.sets[i]))
            return 0;
    return 1;
}

/* The oracle and the candidate use separate, already-populated SEI records.
 * Seeded owners expose differences between retaining and releasing on error. */
int probe_userdata(const uint8_t *src, int size, int kind, int hevc, int allocation,
                   int result[6])
{
    H2645SEI states[2] = {0};
    enum AVCodecID codec = hevc ? AV_CODEC_ID_HEVC : AV_CODEC_ID_H264;
    av_log_set_level(AV_LOG_QUIET);
    for (int side = 0; side < 2; side++) {
        H2645SEI *s = &states[side];
        s->afd.present = 1;
        s->afd.active_format_description = 7;
        s->unregistered.x264_build = 53;
        s->lcevc.info = av_buffer_allocz(3);
        s->dynamic_hdr_plus.info = av_buffer_allocz(4);
        s->dynamic_hdr_vivid.info = av_buffer_allocz(5);
        s->aom_film_grain.enable = 1;
        s->aom_film_grain.sets[2] = av_buffer_allocz(sizeof(AVFilmGrainParams));
        GetByteContext bytes;
        GetBitContext bits;
        bytestream2_init(&bytes, src, size);
        init_get_bits8(&bits, src, size);
        if (allocation >= 0)
            av_max_alloc(allocation);
        if (!side) {
            result[0] = ff_h2645_sei_message_decode(s, kind, codec, &bits, &bytes, NULL);
        } else {
            FFViveSEIMessage msg = {s, codec, &bits, &bytes, NULL};
            uint64_t status;
            if (!vive_common_sei_userdata(src, size, (uintptr_t)&msg, kind,
                                          !hevc, hevc, &status))
                return -1;
            result[3] = (int)status;
        }
        av_max_alloc(SIZE_MAX);
        result[side * 3 + 1] = bytestream2_tell(&bytes);
        result[side * 3 + 2] = s->unregistered.x264_build;
    }
    int equal = !memcmp(result, result + 3, 3 * sizeof(*result)) && equal_state(states, states + 1);
    ff_h2645_sei_reset(states);
    ff_h2645_sei_reset(states + 1);
    return equal;
}
