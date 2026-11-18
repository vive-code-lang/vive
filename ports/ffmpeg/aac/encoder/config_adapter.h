/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "encoder_abi.h"

typedef struct { PutBitContext bits; AACEncContext *s; } AACConfigWriter;

bool ff_vive_aacc_put(uint64_t ref, uint64_t n, uint64_t value)
{
    put_bits(&((AACConfigWriter *)(uintptr_t)ref)->bits, n, value);
    return true;
}
bool ff_vive_aacc_position(uint64_t ref, uint64_t *position)
{
    *position = put_bits_count(&((AACConfigWriter *)(uintptr_t)ref)->bits);
    return true;
}
bool ff_vive_aacc_count(uint64_t ref, uint64_t group, uint64_t *count)
{
    *count = ((AACConfigWriter *)(uintptr_t)ref)->s->pce.num_ele[group];
    return true;
}
bool ff_vive_aacc_item(uint64_t ref, uint64_t group, uint64_t index, uint64_t *pair, uint64_t *tag)
{
    const AACPCEInfo *p = &((AACConfigWriter *)(uintptr_t)ref)->s->pce;
    *pair = group < 3 ? p->pairing[group][index] : 0;
    *tag = p->index[group][index];
    return true;
}

static int put_audio_specific_config(AVCodecContext *avctx)
{
    AACEncContext *s = avctx->priv_data;
    AACConfigWriter writer = { .s = s };
    const char *comment = avctx->flags & AV_CODEC_FLAG_BITEXACT ? "Lavc" : LIBAVCODEC_IDENT;
    avctx->extradata = av_mallocz(32);
    if (!avctx->extradata)
        return AVERROR(ENOMEM);
    init_put_bits(&writer.bits, avctx->extradata, 32);
    av_assert0(vive_aace_config((uintptr_t)&writer, s->profile, s->samplerate_index, s->needs_pce,
                                s->channels, (const uint8_t *)comment, strlen(comment)));
    flush_put_bits(&writer.bits);
    avctx->extradata_size = put_bytes_output(&writer.bits);
    return 0;
}
