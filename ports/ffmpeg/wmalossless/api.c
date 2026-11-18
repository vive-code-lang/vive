/* Exercise libavcodec packet ownership, corruption recovery, flush and drain. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/samplefmt.h"

static int pcm_only;

static int fault_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    int *left = ctx->opaque;
    if (*left) {
        if (*left > 0) --*left;
        return AVERROR(ENOMEM);
    }
    return avcodec_default_get_buffer2(ctx,frame,flags);
}

static void record(const char *kind, int64_t a, int64_t b, int64_t c, int64_t d)
{
    if (pcm_only) return;
    fprintf(stdout, "%s %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 "\n", kind, a,b,c,d);
}

static void sample_bytes(AVFrame *f)
{
    size_t n = f->nb_samples * av_get_bytes_per_sample(f->format);
    for (int ch = 0; ch < f->ch_layout.nb_channels; ++ch)
        if (fwrite(f->extended_data[ch],1,n,stdout) != n) exit(4);
}

static int receive(AVCodecContext *ctx, AVFrame *frame, AVFrame *hold)
{
    int ret;
    while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
        record("audio",frame->nb_samples,frame->format,frame->pts,frame->duration);
        record("layout",frame->sample_rate,frame->ch_layout.nb_channels,frame->ch_layout.u.mask,frame->flags);
        sample_bytes(frame);
        if (!hold->buf[0] && av_frame_ref(hold,frame) < 0) exit(5);
        av_frame_unref(frame);
    }
    return ret;
}

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    const int mode = atoi(argv[2]);
    const char *suffix = strrchr(argv[1],'.');
    int raw = suffix && !strcmp(suffix,".packets");
    pcm_only = mode == 8;
    AVFormatContext *fmt = NULL;
    FILE *input = NULL;
    int stream = 0;
    const AVCodec *decoder = avcodec_find_decoder(AV_CODEC_ID_WMALOSSLESS);
    AVCodecContext *ctx = avcodec_alloc_context3(decoder);
    AVFrame *frame = av_frame_alloc(), *hold = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    if (!ctx || !decoder || !hold || !frame || !packet) return 7;
    if (raw) {
        uint8_t header[12];
        input = fopen(argv[1],"rb");
        if (!input || fread(header,1,sizeof(header),input) != sizeof(header)) return 3;
        ctx->extradata_size = 18;
        ctx->extradata = av_mallocz(18 + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!ctx->extradata) return 8;
        AV_WL16(ctx->extradata,header[0]);
        AV_WL16(ctx->extradata+14,AV_RL16(header+2));
        av_channel_layout_default(&ctx->ch_layout,header[1]);
        ctx->sample_rate = AV_RL32(header+4);
        ctx->block_align = AV_RL32(header+8);
    } else {
        if (avformat_open_input(&fmt,argv[1],NULL,NULL) < 0) return 3;
        stream = av_find_best_stream(fmt,AVMEDIA_TYPE_AUDIO,-1,-1,NULL,0);
        if (stream < 0) return 6;
        if (avcodec_parameters_to_context(ctx,fmt->streams[stream]->codecpar) < 0) return 8;
    }
    if (mode == 10) ctx->block_align = 0;
    if (mode == 11) ctx->block_align = (1 << 21) + 1;
    if (mode == 12) ctx->extradata_size = 17;
    if (mode == 13) AV_WL16(ctx->extradata,12);
    if (mode == 14) AV_WL32(ctx->extradata + 2,0x3ff);
    if (mode == 15) AV_WL16(ctx->extradata + 14,AV_RL16(ctx->extradata+14)|0x38);
    int allocations = mode == 16 ? 1 : -1;
    if (mode == 16 || mode == 17) {
        ctx->opaque = &allocations;
        ctx->get_buffer2 = fault_buffer;
    }
    int ret = avcodec_open2(ctx,decoder,NULL);
    record("open",ret,ctx->sample_fmt,ctx->bits_per_raw_sample,ctx->ch_layout.nb_channels);
    if (mode >= 10 && mode <= 15) {
        if (ret >= 0) return 9;
        goto done;
    }
    if (ret < 0) return 10;
    int index = 0;
    for (;;) {
        if (raw) {
            uint8_t length[4];
            if (fread(length,1,4,input) != 4) break;
            if (av_new_packet(packet,AV_RL32(length)) < 0) return 13;
            if (fread(packet->data,1,packet->size,input) != (size_t)packet->size) return 14;
        } else if (av_read_frame(fmt,packet) < 0) break;
        if (packet->stream_index != stream) {
            av_packet_unref(packet);
            continue;
        }
        if (mode == 5 && index == 3) avcodec_flush_buffers(ctx);
        if (index == 2 || index == 3) {
            if (mode == 1) goto skip;
            if (mode == 2) av_shrink_packet(packet,packet->size/2);
            if (mode == 3 && packet->size >= 2) {
                if (av_packet_make_writable(packet) < 0) return 11;
                packet->data[0] ^= 0xbd;
                packet->data[1] ^= 0xa5;
            }
            if (mode == 4) av_shrink_packet(packet,1);
            if (mode == 6 && packet->size >= 10) {
                if (av_packet_make_writable(packet) < 0) return 12;
                memset(packet->data+packet->size/2,0xff,5);
            }
        }
        for (int rep = 0; rep < (mode == 7 && index == 2 ? 2 : 1); ++rep) {
            ret = avcodec_send_packet(ctx,packet);
            record("input",index,ret,packet->size,packet->pts);
            ret = receive(ctx,frame,hold);
            record("receive",index,ret,0,0);
        }
skip:
        av_packet_unref(packet);
        ++index;
    }
    ret = avcodec_send_packet(ctx,NULL);
    record("drain",ret,0,0,0);
    ret = receive(ctx,frame,hold);
    record("eof",ret,0,0,0);
    avcodec_free_context(&ctx);
    if (hold->buf[0] && !pcm_only) {
        record("retained",hold->nb_samples,hold->format,hold->pts,hold->ch_layout.nb_channels);
        sample_bytes(hold);
    }
done:
    avcodec_free_context(&ctx);
    av_packet_free(&packet);
    av_frame_free(&frame);
    av_frame_free(&hold);
    if (input) fclose(input);
    avformat_close_input(&fmt);
    return 0;
}
