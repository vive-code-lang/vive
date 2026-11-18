/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hls_sample.h>

static const enum AVCodecID codecs[] = {
    AV_CODEC_ID_NONE, AV_CODEC_ID_AAC, AV_CODEC_ID_AC3, AV_CODEC_ID_EAC3, AV_CODEC_ID_H264,
};

static int codec_index(enum AVCodecID id)
{
    for (int i = 1; i < FF_ARRAY_ELEMS(codecs); i++)
        if (id == codecs[i])
            return i;
    return 0;
}

bool ff_vive_hsc_info(uint64_t handle, uint64_t tag, uint64_t codec, uint64_t priming,
                      uint64_t version, uint64_t length)
{
    HLSAudioSetupInfo *info = (HLSAudioSetupInfo *)(uintptr_t)handle;
    info->codec_tag = tag;
    info->codec_id = codecs[codec];
    info->priming = priming;
    info->version = version;
    info->setup_data_length = length;
    return true;
}

bool ff_vive_hsc_tag(uint64_t handle, uint64_t tag)
{
    ((AVCodecParameters *)(uintptr_t)handle)->codec_tag = tag;
    return true;
}

static void set_audio(AVCodecParameters *cp, int rate, uint64_t mask, int bitrate)
{
    cp->sample_rate = rate;
    av_channel_layout_uninit(&cp->ch_layout);
    av_channel_layout_from_mask(&cp->ch_layout, mask);
    cp->bit_rate = bitrate;
}

bool ff_vive_hsc_ac3_setup(uint64_t handle, uint64_t stream, uint64_t *rc)
{
    HLSAudioSetupInfo *info = (HLSAudioSetupInfo *)(uintptr_t)handle;
    AC3HeaderInfo *h = NULL;
    int ret = avpriv_ac3_parse_header(&h, info->setup_data, info->setup_data_length);
    if (ret >= 0)
        set_audio((AVCodecParameters *)(uintptr_t)stream, h->sample_rate, h->channel_layout, h->bit_rate);
    av_free(h);
    *rc = ret < 0 ? ret : 0;
    return true;
}

bool ff_vive_hsc_eac3_setup(uint64_t handle, uint64_t rate, uint64_t mode, uint64_t lfe, uint64_t bitrate)
{
    uint64_t mask = ff_ac3_channel_layout_tab[mode] | (lfe ? AV_CH_LOW_FREQUENCY : 0);
    set_audio((AVCodecParameters *)(uintptr_t)handle, rate, mask, bitrate);
    return true;
}

void ff_hls_senc_read_audio_setup_info(HLSAudioSetupInfo *info, const uint8_t *buf, size_t size)
{
    vive_hls_sample_setup((uintptr_t)info, buf, size, info->setup_data, sizeof(info->setup_data),
                          HLS_MAX_AUDIO_SETUP_DATA_LEN, AV_INPUT_BUFFER_PADDING_SIZE);
}

int ff_hls_senc_parse_audio_setup_info(AVStream *st, HLSAudioSetupInfo *info)
{
    uint64_t rc;
    return vive_hls_sample_stream((uintptr_t)info, (uintptr_t)st->codecpar, info->setup_data, sizeof(info->setup_data),
                                  codec_index(st->codecpar->codec_id), info->codec_tag, AVERROR_INVALIDDATA, &rc)
         ? (int)rc : AVERROR_INVALIDDATA;
}

typedef struct SampleJob {
    HLSCryptoContext *ctx;
    uint8_t iv[16];
} SampleJob;

bool ff_vive_hsc_reset(uint64_t handle, uint64_t video, uint64_t *rc)
{
    SampleJob *j = (SampleJob *)(uintptr_t)handle;
    *rc = av_aes_init(j->ctx->aes_ctx, j->ctx->key, 128, 1);
    if (video)
        memcpy(j->iv, j->ctx->iv, 16);
    return true;
}

bool ff_vive_hsc_crypt(uint64_t handle, uint8_t *data, size_t len, uint64_t video)
{
    SampleJob *j = (SampleJob *)(uintptr_t)handle;
    av_aes_crypt(j->ctx->aes_ctx, data, data, len/16, video ? j->iv : j->ctx->iv, 1);
    return true;
}

bool ff_vive_hsc_audio(uint64_t codec, const uint8_t *data, size_t len,
                       uint64_t *rc, uint64_t *frame, uint64_t *header)
{
    *frame = *header = 0;
    if (codecs[codec] == AV_CODEC_ID_AAC) {
        AACADTSHeaderInfo *h = NULL;
        int ret = avpriv_adts_header_parse(&h, data, len);
        if (ret >= 0) {
            *frame = h->frame_length;
            *header = AV_AAC_ADTS_HEADER_SIZE + (h->crc_absent ? 0 : 2);
        }
        av_free(h);
        *rc = ret;
    } else {
        AC3HeaderInfo *h = NULL;
        int ret = avpriv_ac3_parse_header(&h, data, len);
        if (ret >= 0)
            *frame = h->frame_size;
        av_free(h);
        *rc = ret;
    }
    return true;
}

int ff_hls_senc_decrypt_frame(enum AVCodecID codec_id, HLSCryptoContext *ctx, AVPacket *pkt)
{
    SampleJob job = { .ctx = ctx };
    uint64_t rc, size;
    if (!vive_hls_sample_packet((uintptr_t)&job, pkt->data, pkt->size,
                                codec_index(codec_id), AVERROR_INVALIDDATA, &rc, &size))
        return AVERROR_INVALIDDATA;
    if (!rc)
        av_shrink_packet(pkt, size);
    return (int)rc;
}
