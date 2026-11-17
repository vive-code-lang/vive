/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavformat/rtpdec_formats.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

int main(void)
{
    AVFormatContext *avf = avformat_alloc_context();
    AVStream *st = avformat_new_stream(avf, NULL);
    AVPacket *pkt = av_packet_alloc();
    const RTPDynamicProtocolHandler *handler = ff_rtp_handler_find_by_name("H264", AVMEDIA_TYPE_VIDEO);
    if (!handler || !st || !pkt)
        return 1;
    PayloadContext *ctx = av_mallocz(handler->priv_data_size);
    if (!ctx)
        return 1;
    uint8_t header[8], nal_header[] = { 0x65, 0x11 };
    int seq = 0;
    st->index = 7;
    av_log_set_level(AV_LOG_WARNING);
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned n = AV_RB32(header);
        unsigned mode = header[4], option = header[5], mask = header[6], fault = header[7];
        uint8_t *payload = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
        int counters[256] = { 0 };
        uint32_t timestamp = 919219;
        int ret;
        if (!payload || fread(payload, 1, n, stdin) != n)
            return 1;
        av_packet_unref(pkt);
        pkt->stream_index = 71;
        if (fault)
            av_max_alloc(1);
        if (mode == 0)
            ret = handler->parse_packet(avf, ctx, st, pkt, &timestamp, payload, n, seq++, option);
        else if (mode == 1)
            ret = ff_h264_handle_aggregated_packet(avf, ctx, pkt, payload, n, option, counters, mask);
        else
            ret = ff_h264_handle_frag_packet(pkt, payload, n, option & 1, nal_header, option >> 1);
        if (fault)
            av_max_alloc(INT_MAX);
        uint8_t result[16];
        AV_WB32(result, ret);
        AV_WB32(result + 4, pkt->size);
        AV_WB32(result + 8, pkt->stream_index);
        AV_WB32(result + 12, timestamp);
        if (fwrite(result, 1, sizeof(result), stdout) != sizeof(result))
            return 1;
        if (mode == 1) {
            for (int i = 0; i < 256; i++) {
                AV_WB32(result, counters[i]);
                if (fwrite(result, 1, 4, stdout) != 4)
                    return 1;
            }
        }
        if (pkt->size && fwrite(pkt->data, 1, pkt->size, stdout) != pkt->size)
            return 1;
        av_free(payload);
    }
    handler->close(ctx);
    av_free(ctx);
    av_packet_free(&pkt);
    avformat_free_context(avf);
    return ferror(stdin) || ferror(stdout);
}
