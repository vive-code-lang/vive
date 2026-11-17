/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavformat/avformat.h"
#include "libavutil/log.h"

int main(int argc, char **argv)
{
    AVFormatContext *in = NULL, *out = NULL;
    AVPacket *pkt = av_packet_alloc();
    AVDictionary *opts = NULL;
    int rc;
    if (argc != 4 || !pkt)
        return 1;
    av_log_set_level(AV_LOG_QUIET);
    if ((rc = avformat_open_input(&in, argv[1], NULL, NULL)) < 0 ||
        (rc = avformat_find_stream_info(in, NULL)) < 0 ||
        (rc = avformat_alloc_output_context2(&out, NULL, "segment", argv[2])) < 0)
        goto end;
    for (unsigned i = 0; i < in->nb_streams; i++) {
        AVStream *st = avformat_new_stream(out, NULL);
        if (!st) { rc = AVERROR(ENOMEM); goto end; }
        if ((rc = avcodec_parameters_copy(st->codecpar, in->streams[i]->codecpar)) < 0)
            goto end;
        st->time_base = in->streams[i]->time_base;
    }
    av_dict_set(&opts, "segment_time", "0.13", 0);
    av_dict_set(&opts, "reset_timestamps", "1", 0);
    av_dict_set(&opts, "segment_list", argv[3], 0);
    av_dict_set(&opts, "segment_list_type", "csv", 0);
    if ((rc = avformat_write_header(out, &opts)) < 0)
        goto end;
    while ((rc = av_read_frame(in, pkt)) >= 0) {
        int index = pkt->stream_index;
        av_packet_rescale_ts(pkt, in->streams[index]->time_base, out->streams[index]->time_base);
        if ((rc = av_interleaved_write_frame(out, pkt)) < 0)
            goto end;
    }
    if (rc == AVERROR_EOF)
        rc = av_write_trailer(out);
end:
    av_dict_free(&opts);
    av_packet_free(&pkt);
    avformat_free_context(out);
    avformat_close_input(&in);
    return rc < 0;
}
