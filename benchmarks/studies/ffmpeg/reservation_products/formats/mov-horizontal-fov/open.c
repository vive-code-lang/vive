#include <valgrind/callgrind.h>
/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavutil/spherical.h"
#include "libavutil/stereo3d.h"

int main(int argc, char **argv)
{
    AVFormatContext *format = NULL;
    AVPacket *packet = av_packet_alloc(), *held = av_packet_alloc();
    AVPacketSideData *saved = NULL;
    int saved_count = 0, count = 0;
    if (argc != 3 || !packet || !held)
        return 1;
    CALLGRIND_START_INSTRUMENTATION;
int status = avformat_open_input(&format, argv[1], NULL, NULL);
CALLGRIND_STOP_INSTRUMENTATION;
    printf("open %d\n", status);
    if (status >= 0) {
        status = avformat_find_stream_info(format, NULL);
        int video = av_find_best_stream(format, AVMEDIA_TYPE_VIDEO, -1, -1, NULL, 0);
        printf("info %d video %d\n", status, video);
        if (video >= 0) {
            AVCodecParameters *par = format->streams[video]->codecpar;
            for (int i = 0; i < par->nb_coded_side_data; i++) {
                AVPacketSideData *sd = &par->coded_side_data[i];
                if (sd->type == AV_PKT_DATA_SPHERICAL || sd->type == AV_PKT_DATA_STEREO3D) {
                    AVPacketSideData *copy = av_packet_side_data_new(&saved, &saved_count, sd->type, sd->size, 0);
                    if (!copy) return 2;
                    memcpy(copy->data, sd->data, sd->size);
                }
            }
            while ((status = av_read_frame(format, packet)) >= 0) {
                if (packet->stream_index == video) {
                    if (!held->buf && av_packet_ref(held, packet) < 0) return 3;
                    count++;
                }
                av_packet_unref(packet);
            }
        }
    }
    avformat_close_input(&format);
    printf("terminal %d count %d\n", status, count);
    for (int i = 0; i < saved_count; i++) {
        if (saved[i].type == AV_PKT_DATA_SPHERICAL) {
            const AVSphericalMapping *m = (const AVSphericalMapping *)saved[i].data;
            printf("spherical %zu %d\n", saved[i].size, m->projection);
        } else {
            const AVStereo3D *v = (const AVStereo3D *)saved[i].data;
            printf("stereo %zu %d %d %d %d %u %d/%d %d/%d\n", saved[i].size, v->type,
                   v->flags, v->view, v->primary_eye, v->baseline,
                   v->horizontal_disparity_adjustment.num, v->horizontal_disparity_adjustment.den,
                   v->horizontal_field_of_view.num, v->horizontal_field_of_view.den);
        }
    }
    if (held->buf) {
        FILE *file = fopen(argv[2], "wb");
        if (!file || fwrite(held->data, 1, held->size, file) != (size_t)held->size || fclose(file)) return 4;
        printf("held %d %d %"PRId64" %"PRId64"\n", held->size, av_buffer_get_ref_count(held->buf), held->pts, held->dts);
    }
    av_packet_side_data_free(&saved, &saved_count);
    av_packet_free(&held);
    av_packet_free(&packet);
    return 0;
}
