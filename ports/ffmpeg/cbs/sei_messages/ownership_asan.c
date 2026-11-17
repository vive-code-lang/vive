/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The last surviving SEI owns an extension when another message is deleted. */
#include <stdio.h>
#include <string.h>
#include "libavcodec/cbs_internal.h"
#include "libavcodec/cbs_sei.h"
#include "libavutil/refstruct.h"

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    enum AVCodecID codec = !strcmp(argv[1], "avc") ? AV_CODEC_ID_H264 :
                           !strcmp(argv[1], "hevc") ? AV_CODEC_ID_HEVC : AV_CODEC_ID_VVC;
    CodedBitstreamContext *ctx = NULL;
    CodedBitstreamFragment au = {0};
    SEIRawMessage *survivor = NULL, *fresh = NULL;
    if (ff_cbs_init(&ctx, codec, NULL) < 0 ||
        ff_cbs_sei_add_message(ctx, &au, 1, 144, NULL, NULL) < 0 ||
        ff_cbs_sei_add_message(ctx, &au, 1, 137, NULL, NULL) < 0 ||
        ff_cbs_sei_find_message(ctx, &au, 137, &survivor) < 0)
        return 2;
    survivor->extension_data = av_refstruct_allocz(1);
    if (!survivor->extension_data) return 2;
    survivor->extension_bit_length = 5;
    survivor->payload_size = 9;
    ff_cbs_sei_delete_message_type(ctx, &au, 144);
    if (ff_cbs_sei_add_message(ctx, &au, 1, 144, NULL, NULL) < 0 ||
        ff_cbs_sei_find_message(ctx, &au, 144, &fresh) < 0)
        return 2;

    const int stale = fresh->extension_data != NULL;
    printf("append extension=%d bits=%zu size=%u\n", stale, fresh->extension_bit_length, fresh->payload_size);
    fflush(stdout);
    /* In the original FFmpeg both records now release the same reference. */
    ff_cbs_fragment_free(&au);
    ff_cbs_close(&ctx);
    return stale;
}
