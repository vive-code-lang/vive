/* Exercise the original video_image_display on an actual AVCodec-produced frame, including packed
 * formats SDL can allocate even when a renderer omits them from its AVFilter negotiation list. */
static int s24_read_frame(const char *file, AVFrame *f)
{
    AVFormatContext *input = NULL;
    AVCodecContext *ctx = NULL;
    const AVCodec *codec = NULL;
    AVPacket *pkt = av_packet_alloc();
    int stream, ret = avformat_open_input(&input, file, NULL, NULL);
    if (ret < 0 || (ret = avformat_find_stream_info(input, NULL)) < 0 ||
        (stream = ret = av_find_best_stream(input, AVMEDIA_TYPE_VIDEO, -1, -1, &codec, 0)) < 0)
        goto done;
    ctx = avcodec_alloc_context3(codec);
    if (!ctx || (ret = avcodec_parameters_to_context(ctx, input->streams[stream]->codecpar)) < 0 ||
        (ret = avcodec_open2(ctx, codec, NULL)) < 0) goto done;
    while ((ret = av_read_frame(input, pkt)) >= 0) {
        if (pkt->stream_index == stream) {
            ret = avcodec_send_packet(ctx, pkt);
            if (ret >= 0) ret = avcodec_receive_frame(ctx, f);
            if (ret != AVERROR(EAGAIN)) break;
        }
        av_packet_unref(pkt);
    }
done:
    av_packet_free(&pkt);avcodec_free_context(&ctx);avformat_close_input(&input);return ret;
}

static SDL_YUV_CONVERSION_MODE independent_mode(const AVFrame *f)
{
    switch (f->format) {
    case AV_PIX_FMT_YUV420P: case AV_PIX_FMT_YUYV422: case AV_PIX_FMT_UYVY422:
        if (f->color_range==AVCOL_RANGE_JPEG) return SDL_YUV_CONVERSION_JPEG;
        if (f->colorspace==AVCOL_SPC_BT709) return SDL_YUV_CONVERSION_BT709;
        if (f->colorspace==AVCOL_SPC_BT470BG || f->colorspace==AVCOL_SPC_SMPTE170M) return SDL_YUV_CONVERSION_BT601;
    }
    return SDL_YUV_CONVERSION_AUTOMATIC;
}

static Uint32 independent_format(const AVFrame *f)
{
    switch(f->format) {
    case AV_PIX_FMT_YUV420P: return SDL_PIXELFORMAT_IYUV;
    case AV_PIX_FMT_YUYV422: return SDL_PIXELFORMAT_YUY2;
    case AV_PIX_FMT_UYVY422: return SDL_PIXELFORMAT_UYVY;
    case AV_PIX_FMT_BGRA: return SDL_PIXELFORMAT_BGRA32;
    default: return SDL_PIXELFORMAT_UNKNOWN;
    }
}

static const uint8_t *s24_plane(const AVFrame *f, int plane)
{
    int h=plane?(f->height+1)/2:f->height;
    return f->data[plane]+(f->linesize[plane]<0?(h-1)*f->linesize[plane]:0);
}
static int s24_reference(SDL_Texture **t, AVFrame *f, int *loaded, SDL_Rect *dst)
{
    int rc=0; SDL_SetYUVConversionMode(independent_mode(f));
    if (!*loaded) {
        if (!*t) *t=SDL_CreateTexture(renderer,independent_format(f),SDL_TEXTUREACCESS_STREAMING,f->width,f->height);
        if (!*t) rc=-1;
        else if(f->format==AV_PIX_FMT_YUV420P)
            rc=SDL_UpdateYUVTexture(*t,NULL,s24_plane(f,0),abs(f->linesize[0]),s24_plane(f,1),abs(f->linesize[1]),s24_plane(f,2),abs(f->linesize[2]));
        else rc=SDL_UpdateTexture(*t,NULL,s24_plane(f,0),abs(f->linesize[0]));
        if (!rc) *loaded=1;
    }
    if (!rc) rc=SDL_RenderCopyEx(renderer,*t,NULL,dst,0,NULL,f->linesize[0]<0?SDL_FLIP_VERTICAL:SDL_FLIP_NONE);
    SDL_SetYUVConversionMode(SDL_YUV_CONVERSION_AUTOMATIC);return rc;
}

static int s24_display(int argc, char **argv)
{
    static const enum AVColorRange ranges[]={AVCOL_RANGE_MPEG,AVCOL_RANGE_MPEG,AVCOL_RANGE_JPEG,AVCOL_RANGE_MPEG,AVCOL_RANGE_MPEG,AVCOL_RANGE_MPEG,AVCOL_RANGE_MPEG};
    static const enum AVColorSpace spaces[]={AVCOL_SPC_BT470BG,AVCOL_SPC_BT709,AVCOL_SPC_BT709,AVCOL_SPC_SMPTE170M,AVCOL_SPC_BT2020_NCL,AVCOL_SPC_BT709,AVCOL_SPC_BT709};
    if(argc!=3 && argc!=4) return 80;
    VideoState *s=av_mallocz(sizeof(*s));AVFrame *f=av_frame_alloc();int rc=0,external=!strcmp(argv[1],"reference");
    if(!s || !f || s24_read_frame(argv[2],f)<0) { rc=80;goto done; }
    if (argc==4 && !strcmp(argv[3],"flip")) {
        int planes=f->format==AV_PIX_FMT_YUV420P?3:1;
        for(int plane=0;plane<planes;plane++) {
            int h=plane?(f->height+1)/2:f->height;
            f->data[plane]+=(h-1)*f->linesize[plane];f->linesize[plane]= -f->linesize[plane];
        }
    }
    if(SDL_Init(SDL_INIT_VIDEO)<0) { rc=81;goto done; }
    window=SDL_CreateWindow("Actual FFplay color output",0,0,f->width,f->height,SDL_WINDOW_SHOWN);
    renderer=SDL_CreateRenderer(window,-1,SDL_RENDERER_ACCELERATED|SDL_RENDERER_PRESENTVSYNC);
    if(!renderer)renderer=SDL_CreateRenderer(window,-1,0);
    if(!renderer || SDL_GetRendererInfo(renderer,&renderer_info)<0) { rc=82;goto done; }
    s->width=f->width;s->height=f->height;s->pictq.max_size=VIDEO_PICTURE_QUEUE_SIZE;s->pictq.size=1;
    Frame *vp=frame_queue_peek_last(&s->pictq);vp->frame=f;vp->width=f->width;vp->height=f->height;vp->sar=(AVRational){1,1};
    SDL_Rect dest={0,0,f->width,f->height};
    for (unsigned i=0;i<FF_ARRAY_ELEMS(ranges);i++) {
        f->color_range=ranges[i];f->colorspace=spaces[i];if(i!=6)vp->uploaded=0;
        SDL_SetRenderDrawColor(renderer,0,0,0,255);SDL_RenderClear(renderer);
        if(external)s24_reference(&s->vid_texture,f,&vp->uploaded,&dest);else video_image_display(s);
        SDL_RenderPresent(renderer);
        printf("frame %u fmt=%s range=%u space=%u published=%d flip=%d reset=%d\n",i,av_get_pix_fmt_name(f->format),(unsigned)ranges[i],(unsigned)spaces[i],vp->uploaded,vp->flip_v,(int)SDL_GetYUVConversionMode());
    }
done:
    if(s && s->vid_texture) SDL_DestroyTexture(s->vid_texture);
    if(renderer) SDL_DestroyRenderer(renderer);
    if(window) SDL_DestroyWindow(window);
    SDL_Quit();av_frame_free(&f);av_free(s);return rc;
}
int main(int, char **);
int main(int argc, char **argv) {
    if(argc==2 && !strcmp(argv[1],"grid")) {
        AVFrame *frame=av_frame_alloc(); unsigned samples=0;
        if(!frame)return 83;
        for(int fmt=-1;fmt<=AV_PIX_FMT_NB;fmt++) {
            for(int range=-1;range<=AVCOL_RANGE_NB;range++) {
                for(int space=-1;space<=AVCOL_SPC_NB;space++) {
                    frame->format=fmt;frame->color_range=range;frame->colorspace=space;
                    set_sdl_yuv_conversion_mode(frame);unsigned char active=(unsigned char)SDL_GetYUVConversionMode();fwrite(&active,1,1,stdout);samples++;
                }
            }
        }
        set_sdl_yuv_conversion_mode(NULL);unsigned char reset=(unsigned char)SDL_GetYUVConversionMode();fwrite(&reset,1,1,stdout);
        av_frame_free(&frame);return samples?0:84;
    }
    return s24_display(argc,argv);
}
