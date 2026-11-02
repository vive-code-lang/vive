/* Exercise the finite native SDL state space before collecting guest instructions. */
int main(int argc, char **argv) {
    AVFrame *frame=av_frame_alloc();
    static const int formats[]={AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUYV422,AV_PIX_FMT_UYVY422,AV_PIX_FMT_BGRA};
    static const int spaces[]={AVCOL_SPC_BT709,AVCOL_SPC_SMPTE170M,AVCOL_SPC_BT470BG,AVCOL_SPC_BT2020_NCL};
    for (int i=0;i<32;++i) {
        frame->format=formats[i&3]; frame->color_range=i&4?AVCOL_RANGE_JPEG:AVCOL_RANGE_MPEG;
        frame->colorspace=spaces[i>>3];
        SDL_YUV_CONVERSION_MODE expected=SDL_YUV_CONVERSION_AUTOMATIC;
        if ((i&3)!=3) {
            if (i&4) expected=SDL_YUV_CONVERSION_JPEG;
            else if ((i>>3)==0) expected=SDL_YUV_CONVERSION_BT709;
            else if ((i>>3)<3) expected=SDL_YUV_CONVERSION_BT601;
        }
        set_sdl_yuv_conversion_mode(frame);
        const SDL_YUV_CONVERSION_MODE selected=SDL_GetYUVConversionMode();
        set_sdl_yuv_conversion_mode(NULL);
        const SDL_YUV_CONVERSION_MODE reset=SDL_GetYUVConversionMode();
        if (selected!=expected || reset!=SDL_YUV_CONVERSION_AUTOMATIC) return 3;
        printf("%d %d %d\n",i,selected,reset);
    }
    av_frame_free(&frame); return 0;
}
