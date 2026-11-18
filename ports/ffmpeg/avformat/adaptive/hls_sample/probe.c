/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "libavformat/hls_sample_encryption.h"
#include "libavutil/aes.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include <stdio.h>

static const enum AVCodecID audio[] = { AV_CODEC_ID_AAC, AV_CODEC_ID_AC3, AV_CODEC_ID_EAC3, AV_CODEC_ID_NONE };
static const char tags[][5] = { "zaac", "zac3", "zec3", "none" };

static void setup(void)
{
    AVFormatContext *f = avformat_alloc_context();
    AVStream *st = avformat_new_stream(f, NULL);
    AVCodecParameters *p = st->codecpar;
    for (int k = 0; k < 4; k++) {
        for (unsigned i = 0; i < 1024; i++) {
            HLSAudioSetupInfo s;
            memset(&s, 0, sizeof(s));
            uint8_t buf[36];
            memcpy(buf, tags[k], 4);
            for (int j = 4; j < sizeof(buf); j++)
                buf[j] = i * 13 + j * 71;
            buf[7] = i % 17;
            if (audio[k] == AV_CODEC_ID_AC3 && (i & 1))
                memcpy(buf+8,"\x0b\x77\0\0\x1e\x40\x40",7);
            ff_hls_senc_read_audio_setup_info(&s, buf, i % sizeof(buf));
            fwrite(&s, sizeof(s), 1, stdout);
            p->codec_id = audio[k];
            int rc = ff_hls_senc_parse_audio_setup_info(st, &s);
            printf("stream %d %u %d %llu %lld\n", rc, p->codec_tag, p->sample_rate,
                   (unsigned long long)p->ch_layout.u.mask, (long long)p->bit_rate);
        }
    }
    avformat_free_context(f);
}

static void packet(HLSCryptoContext *ctx, enum AVCodecID id, uint8_t *data, int len)
{
    AVPacket p = { .data = data, .size = len };
    memset(data+len, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    int rc = ff_hls_senc_decrypt_frame(id, ctx, &p);
    printf("packet %d %d\n", rc, p.size);
    fwrite(data, 1, len + AV_INPUT_BUFFER_PADDING_SIZE, stdout);
    fwrite(ctx->iv, 1, 16, stdout);
}

static void video(HLSCryptoContext *ctx)
{
    uint8_t buf[4096];
    for (unsigned i = 0; i < 540; i++) {
        int at = 0;
        for (unsigned j = 0; j < 4; j++) {
            if ((i+j) & 1)
                buf[at++] = 0;
            AV_WB24(buf+at, 1);
            at += 3;
            buf[at++] = (uint8_t[]){1,5,7}[(i+j)%3];
            int size = (i + j*37) % 540;
            for (int p = 0; p < size; p++)
                buf[at+p] = 1 + (i+p*51) % 255;
            if (size > 9 && (i+j)%3)
                AV_WB24(buf+at+5, 3);
            at += size;
        }
        packet(ctx, AV_CODEC_ID_H264, buf, at);
    }
}

static void frames(HLSCryptoContext *ctx)
{
    uint8_t buf[4096];
    for (int k = 0; k < 3; k++) {
        for (int i = 0; i < 240; i++) {
            int at = 0;
            for (int j = 0; j < 3; j++) {
                int size = k == 1 ? 128 : 16 + i*2;
                if (i & 1)
                    buf[at++] = 0x55;
                for (int n=0; n<size; n++)
                    buf[at+n] = (17*n+19*i)^j;
                if (k == 0) {
                    memcpy(buf+at,"\xff\xf0\x50\x80\0\x1f\xfc",7);
                    buf[at+1] |= i&1;
                    buf[at+4] = size >> 3;
                    buf[at+5] |= (size & 7) << 5;
                } else if (k == 1) {
                    memcpy(buf+at,"\x0b\x77\0\0\0\x40\x40",7);
                } else {
                    memcpy(buf+at,"\x0b\x77\0\0\x34\x80\0",7);
                    AV_WB16(buf+at+2,size/2-1);
                }
                at += size;
            }
            packet(ctx,audio[k],buf,at);
        }
    }
}

int main(void)
{
    HLSCryptoContext ctx = { .aes_ctx = av_aes_alloc() };
    for (int j = 0; j < 16; j++) {
        ctx.key[j] = 23*j+5;
        ctx.iv[j] = 251-11*j;
    }
    setup();
    video(&ctx);
    frames(&ctx);
    av_free(ctx.aes_ctx);
    return ferror(stdout) != 0;
}
