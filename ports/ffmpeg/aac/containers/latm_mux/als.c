/* Repacketize a prefix of the real upstream ALS recording on its decoded frame boundaries. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavformat/avformat.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static int read_block(uint8_t **data)
{
    uint8_t header[4];
    size_t n = fread(header, 1, sizeof(header), stdin);
    if (!n && feof(stdin))
        return AVERROR_EOF;
    if (n != sizeof(header))
        return AVERROR_INVALIDDATA;
    int size = AV_RB32(header);
    *data = av_mallocz((size_t)size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!*data || fread(*data, 1, size, stdin) != (size_t)size)
        return AVERROR_INVALIDDATA;
    return size;
}

/* The first block is the ASC read from LATM. Each remaining block is one
 * extracted ALS access unit. Open a fresh decoder from those bytes alone. */
static int decode_blocks(void)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_MP4ALS);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    int result = 1;
    if (!codec || !ctx || !packet || !frame)
        goto end;
    ctx->extradata_size = read_block(&ctx->extradata);
    if (ctx->extradata_size <= 0 || avcodec_open2(ctx, codec, NULL) < 0)
        goto end;
    for (;;) {
        uint8_t *data = NULL;
        int size = read_block(&data);
        int flush = size == AVERROR_EOF;
        if (!flush && (size < 0 || av_packet_from_data(packet, data, size) < 0)) {
            av_free(data);
            goto end;
        }
        if (avcodec_send_packet(ctx, flush ? NULL : packet) < 0)
            goto end;
        av_packet_unref(packet);
        int ret;
        while ((ret = avcodec_receive_frame(ctx, frame)) == 0) {
            if (frame->format != AV_SAMPLE_FMT_S16)
                goto end;
            int count = frame->nb_samples * frame->ch_layout.nb_channels;
            for (int i = 0; i < count; i++) {
                uint8_t sample[2];
                AV_WL16(sample, ((int16_t *)frame->data[0])[i]);
                if (fwrite(sample, 2, 1, stdout) != 1)
                    goto end;
            }
            av_frame_unref(frame);
        }
        if (ret != (flush ? AVERROR_EOF : AVERROR(EAGAIN)))
            goto end;
        if (flush)
            break;
    }
    result = 0;
end:
    av_frame_free(&frame);
    av_packet_free(&packet);
    avcodec_free_context(&ctx);
    return result;
}

int main(int argc,char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--decode"))
        return decode_blocks();
    AVFormatContext *in=NULL,*out=NULL;
    AVCodecContext *dec=NULL;
    const AVCodec *codec=NULL;
    AVPacket *input=av_packet_alloc(),*packet=av_packet_alloc();
    AVFrame *frame=av_frame_alloc();
    if (argc!=3 || avformat_open_input(&in,argv[1],NULL,NULL)<0 || avformat_find_stream_info(in,NULL)<0)
        return 2;
    int si=av_find_best_stream(in,AVMEDIA_TYPE_AUDIO,-1,-1,&codec,0);
    if (si<0 || !(dec=avcodec_alloc_context3(codec)) || avcodec_parameters_to_context(dec,in->streams[si]->codecpar)<0 ||
        avcodec_open2(dec,codec,NULL)<0 || avformat_alloc_output_context2(&out,NULL,"mp4",argv[2])<0) return 2;
    AVStream *st=avformat_new_stream(out,NULL);
    int rate=dec->sample_rate;
    if (!st || avcodec_parameters_copy(st->codecpar,in->streams[si]->codecpar)<0) return 2;
    st->time_base=(AVRational){1,rate};
    if (avio_open(&out->pb,argv[2],AVIO_FLAG_WRITE)<0 || avformat_write_header(out,NULL)<0) return 2;
    if (av_read_frame(in,input)<0 || input->stream_index!=si) return 2;
    uint8_t *begin=input->data;
    int original=input->size;
    int64_t pts=0;
    for (int i=0;i<4;++i) {
        int got;
        int used=ffcodec(codec)->cb.decode(dec,frame,&got,input);
        if (used<=0 || !got || av_new_packet(packet,used)<0) return 3;
        memcpy(packet->data,input->data,used);
        packet->pts=packet->dts=pts;
        packet->duration=frame->nb_samples;
        packet->stream_index=st->index;
        if (!i) packet->flags|=AV_PKT_FLAG_KEY;
        av_packet_rescale_ts(packet,(AVRational){1,rate},st->time_base);
        int write=av_interleaved_write_frame(out,packet);
        if (write<0) return 3;
        printf("%d %d\n",used,frame->nb_samples);
        input->data+=used;input->size-=used;pts+=frame->nb_samples;
        av_frame_unref(frame);
    }
    input->data=begin;input->size=original;
    if (av_write_trailer(out)<0) return 3;
    avio_closep(&out->pb);avformat_free_context(out);avformat_close_input(&in);avcodec_free_context(&dec);
    av_packet_free(&packet);av_packet_free(&input);av_frame_free(&frame);
    return 0;
}
