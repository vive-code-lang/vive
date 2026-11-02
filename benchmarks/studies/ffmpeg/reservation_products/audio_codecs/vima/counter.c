/* Count the original AVCodec send and receive. Input creation, comparison and
 * held AVFrame release take place outside the measured interval. */
#include <stdint.h>
#include <stdio.h>
#include <valgrind/callgrind.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"

int main(int argc, char **argv)
{
    const AVCodec *decoder = avcodec_find_decoder_by_name("adpcm_vima");
    AVCodecContext *context = avcodec_alloc_context3(decoder);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    FILE *stream = argc == 2 ? fopen(argv[1], "rb") : NULL;
    if (!stream || !decoder || !context || !frame || !packet)
        return 1;
    av_channel_layout_default(&context->ch_layout, 2);
    context->sample_rate = 22050;
    context->thread_count = 1;
    if (avcodec_open2(context, decoder, NULL) < 0)
        return 2;

    int count = 0;
    uint8_t length[4];
    while (fread(length, 1, 4, stream) == 4) {
        int size = AV_RB32(length);
        if (av_new_packet(packet, size) < 0 ||
            fread(packet->data, 1, size, stream) != (size_t)size)
            return 3;
        CALLGRIND_TOGGLE_COLLECT;
        int submit = avcodec_send_packet(context, packet);
        int receive = avcodec_receive_frame(context, frame);
        CALLGRIND_TOGGLE_COLLECT;
        if (submit < 0 || receive < 0 || frame->format != AV_SAMPLE_FMT_S16)
            return 4;
        size_t words = (size_t)frame->nb_samples * frame->ch_layout.nb_channels;
        if (fwrite(frame->data[0], 2, words, stdout) != words)
            return 5;
        count++;
        av_frame_unref(frame);
        av_packet_unref(packet);
    }
    fclose(stream);
    av_frame_free(&frame);
    av_packet_free(&packet);
    avcodec_free_context(&context);
    return count == 0;
}
