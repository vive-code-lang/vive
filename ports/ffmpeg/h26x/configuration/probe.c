/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/cbs_h2645.h"
#include "libavcodec/cbs_internal.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static void log_message(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        printf("log %d ", level);
        vprintf(fmt, args);
    }
}

int main(int argc, char **argv)
{
    enum AVCodecID codec = !strcmp(argv[1], "h264") ? AV_CODEC_ID_H264 :
                           !strcmp(argv[1], "hevc") ? AV_CODEC_ID_HEVC : AV_CODEC_ID_VVC;
    const CodedBitstreamUnitType none = UINT32_MAX;
    CodedBitstreamContext *ctx = NULL;
    CodedBitstreamFragment frag = {0};
    av_log_set_callback(log_message);
    uint8_t prefix[5];
    while (fread(prefix, 1, sizeof(prefix), stdin) == sizeof(prefix)) {
        if (!ctx) {
            if (ff_cbs_init(&ctx, codec, NULL) < 0)
                return 1;
            ctx->decompose_unit_types = &none;
            ctx->nb_decompose_unit_types = 0;
        }
        unsigned op = prefix[0], n = AV_RB32(prefix + 1);
        uint8_t *bytes = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!bytes || fread(bytes, 1, n, stdin) != n)
            return 2;
        int ret;
        if (op == 2) {
            ff_cbs_close(&ctx);
            av_free(bytes);
            continue;
        }
        if (op == 1) {
            AVCodecParameters par = { .codec_id = codec, .extradata = bytes, .extradata_size = n };
            ret = ff_cbs_read_extradata(ctx, &frag, &par);
        } else {
            ret = ff_cbs_read(ctx, &frag, NULL, bytes, n);
        }
        CodedBitstreamH2645Context *common = ctx->priv_data;
        printf("read %d %d %d %d %d\n", ret, common->mp4, common->nal_length_size,
               common->read_packet.nb_nals, frag.nb_units);
        for (int i = 0; i < frag.nb_units; i++) {
            CodedBitstreamUnit *unit = &frag.units[i];
            printf("unit %u %zu %zu %d\n", unit->type, unit->data_size, unit->data_bit_padding,
                   unit->data_ref->buffer == frag.data_ref->buffer);
            fwrite(unit->data, 1, unit->data_size, stdout);
        }
        ff_cbs_fragment_reset(&frag);
        av_free(bytes);
    }
    ff_cbs_fragment_free(&frag);
    ff_cbs_close(&ctx);
    return ferror(stdin) || ferror(stdout);
}
