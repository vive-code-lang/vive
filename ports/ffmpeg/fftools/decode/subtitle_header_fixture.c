/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"

static int fail_header_copy;
static void *header_slot;
static unsigned header_releases;

static void *copy_header(const void *source, size_t length)
{
    return fail_header_copy ? NULL : av_memdup(source, length);
}

static void release_pointer(void *slot)
{
    if (header_slot && slot == header_slot)
        header_releases++;
    av_freep(slot);
}

#define av_memdup copy_header
#define av_freep release_pointer
#include TARGET_DECODER_SOURCE
#undef av_memdup
#undef av_freep

int subtitle_fixture_cli_main(int argc, char **argv);

static void exercise_header(int owned, int inject_failure)
{
    static const uint8_t payload[] = "[Script Info]\nTitle: retained subtitle header\n";
    DecoderPriv *dp = av_mallocz(sizeof(*dp));
    Decoder *decoder = dp ? &dp->dec : NULL;
    AVCodecParameters *par = avcodec_parameters_alloc();
    AVDictionary *options = NULL;
    DecoderOpts opts = { .codec = avcodec_find_decoder(AV_CODEC_ID_ASS),
                         .par = par, .time_base = { 1, 1000 } };
    av_assert0(dp && par && opts.codec);
    dp->dec.class = &dec_class;
    par->codec_type = AVMEDIA_TYPE_SUBTITLE;
    par->codec_id = AV_CODEC_ID_ASS;
    par->extradata_size = sizeof(payload) - 1;
    par->extradata = av_mallocz(par->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE);
    av_assert0(par->extradata);
    memcpy(par->extradata, payload, par->extradata_size);

    fail_header_copy = inject_failure;
    int status = dec_open(dp, &options, &opts, NULL);
    fail_header_copy = 0;
    if (inject_failure) {
        av_assert0(status == AVERROR(ENOMEM));
        av_assert0(!decoder->subtitle_header && !decoder->subtitle_header_size);
    } else {
        av_assert0(status == 0 && decoder->subtitle_header_size == sizeof(payload) - 1);
        av_assert0((decoder->subtitle_header != dp->dec_ctx->subtitle_header) == owned);
        av_assert0(!memcmp(decoder->subtitle_header, payload, sizeof(payload) - 1));
        if (owned) {
            memset(dp->dec_ctx->subtitle_header, 0xAF, sizeof(payload) - 1);
            avcodec_free_context(&dp->dec_ctx);
            av_assert0(!memcmp(decoder->subtitle_header, payload, sizeof(payload) - 1));
        }
    }
    header_slot = &decoder->subtitle_header;
    header_releases = 0;
    dec_free(&decoder);
    av_assert0(!decoder && header_releases == owned);
    header_slot = NULL;
    avcodec_parameters_free(&par);
    av_dict_free(&options);
    printf("owned=%d copy_failure=%d status=%d released=%u bytes=%zu\n",
           owned, inject_failure, status, header_releases, sizeof(payload) - 1);
}

int main(int argc, char **argv)
{
    if (argc == 3 && !strcmp(argv[1], "--header-fixture")) {
        int owned = atoi(argv[2]);
        exercise_header(owned, 0);
        if (owned)
            exercise_header(owned, 1);
        return 0;
    }
    return subtitle_fixture_cli_main(argc, argv);
}
