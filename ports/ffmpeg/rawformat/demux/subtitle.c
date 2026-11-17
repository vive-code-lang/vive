/* Produce an ordinary DVB subtitle display set; decode it through the registered raw demuxer. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"

static void encode(const char *path)
{
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_DVB_SUBTITLE);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    assert(codec && ctx);
    ctx->width = 720; ctx->height = 576; ctx->time_base = (AVRational){1,1000};
    assert(avcodec_open2(ctx, codec, NULL) == 0);
    uint8_t pixels[64*16], buf[65536];
    uint32_t colors[] = {0, UINT32_C(0xffffffff), UINT32_C(0xffcc2233), UINT32_C(0xff22cc44)};
    for (unsigned i = 0; i < sizeof(pixels); i++) pixels[i] = (i / 3 + i / 64) % 4;
    AVSubtitleRect rect = { .x = 30, .y = 40, .w = 64, .h = 16, .nb_colors = 4, .type = SUBTITLE_BITMAP,
                            .data = {pixels,(uint8_t *)colors}, .linesize = {64} };
    AVSubtitleRect *rects[] = {&rect};
    AVSubtitle sub = {.end_display_time = 1000, .num_rects = 1, .rects = rects};
    int size = avcodec_encode_subtitle(ctx, buf, sizeof(buf), &sub);
    FILE *f = fopen(path, "wb");
    assert(size > 0 && f && fwrite(buf,1,size,f) == (size_t)size);
    fclose(f);
    avcodec_free_context(&ctx);
}

static void decode(const char *path, const char *out)
{
    AVFormatContext *fmt = NULL;
    AVPacket *pkt = av_packet_alloc();
    AVDictionary *opts = NULL;
    assert(!av_dict_set(&opts, "raw_packet_size","4096",0));
    assert(avformat_open_input(&fmt,path,av_find_input_format("dvbsub"),&opts) == 0);
    av_dict_free(&opts);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_DVB_SUBTITLE);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    assert(codec && ctx && pkt && avcodec_parameters_to_context(ctx, fmt->streams[0]->codecpar) == 0);
    assert(avcodec_open2(ctx,codec,NULL) == 0);
    FILE *f = fopen(out,"wb");
    int rectangles = 0;
    assert(f);
    while (av_read_frame(fmt,pkt) >= 0) {
        AVSubtitle sub = {0};
        int got = 0;
        assert(avcodec_decode_subtitle2(ctx,&sub,&got,pkt) >= 0);
        if (got) {
            printf("subtitle %u %u %u\n",sub.start_display_time,sub.end_display_time,sub.num_rects);
            for (unsigned i = 0; i < sub.num_rects; i++) {
                AVSubtitleRect *r = sub.rects[i];
                assert(r->type == SUBTITLE_BITMAP);
                printf("rect %d %d %d %d %d\n",r->x,r->y,r->w,r->h,r->nb_colors);
                for (int y = 0; y < r->h; y++)
                    assert(fwrite(r->data[0]+y*r->linesize[0],1,r->w,f) == (size_t)r->w);
                assert(fwrite(r->data[1],sizeof(uint32_t),r->nb_colors,f) == (size_t)r->nb_colors);
                rectangles++;
            }
        }
        avsubtitle_free(&sub); av_packet_unref(pkt);
    }
    assert(rectangles);
    fclose(f);
    av_packet_free(&pkt); avcodec_free_context(&ctx); avformat_close_input(&fmt);
}

int main(int argc, char **argv)
{
    if (argc == 3 && !strcmp(argv[1],"encode")) encode(argv[2]);
    else { assert(argc == 4 && !strcmp(argv[1],"decode")); decode(argv[2],argv[3]); }
}
