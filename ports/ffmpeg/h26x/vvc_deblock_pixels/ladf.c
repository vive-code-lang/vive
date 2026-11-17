/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Signal LADF without changing any deblocking QP. */
#include <stdio.h>
#include "libavformat/avformat.h"
#include "libavcodec/cbs.h"
#include "libavcodec/cbs_h266.h"
#include "libavcodec/vvc.h"

int main(int argc, char **argv)
{
    AVFormatContext *in = NULL;
    CodedBitstreamContext *ctx = NULL;
    CodedBitstreamFragment f = { 0 };
    AVPacket *pkt = av_packet_alloc();
    int changed = 0;
    if (argc != 3 || avformat_open_input(&in, argv[1], NULL, NULL) < 0 ||
        ff_cbs_init(&ctx, AV_CODEC_ID_VVC, NULL) < 0) return 2;
    FILE *stream = fopen(argv[2], "wb");
    if (!stream) return 3;
    while (av_read_frame(in, pkt) >= 0) {
        if (ff_cbs_read_packet(ctx, &f, pkt) < 0) return 4;
        for (int i = 0; i < f.nb_units; i++) {
            CodedBitstreamUnit *u = &f.units[i];
            if (u->type == VVC_SPS_NUT && u->content) {
                H266RawSPS *sps = u->content;
                sps->sps_ladf_enabled_flag = 1;
                sps->sps_num_ladf_intervals_minus2 = 0;
                sps->sps_ladf_lowest_interval_qp_offset = 0;
                sps->sps_ladf_qp_offset[0] = 0;
                sps->sps_ladf_delta_threshold_minus1[0] = 31;
                changed++;
            }
        }
        if (ff_cbs_write_fragment_data(ctx,&f) < 0) return 5;
        if (fwrite(f.data,1,f.data_size,stream) != f.data_size) return 6;
        ff_cbs_fragment_reset(&f); av_packet_unref(pkt);
    }
    fclose(stream);
    av_packet_free(&pkt); avformat_close_input(&in);
    ff_cbs_fragment_free(&f); ff_cbs_close(&ctx);
    return changed == 0;
}
