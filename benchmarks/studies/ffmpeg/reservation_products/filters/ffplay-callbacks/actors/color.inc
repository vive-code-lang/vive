#include <valgrind/callgrind.h>
static int s24_cost(void)
{
    AVFrame *f=av_frame_alloc();
    static const int pix[]={AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUYV422,AV_PIX_FMT_UYVY422,AV_PIX_FMT_BGRA};
    static const int spaces[]={AVCOL_SPC_BT709,AVCOL_SPC_SMPTE170M,AVCOL_SPC_BT470BG,AVCOL_SPC_BT2020_NCL};
    uint64_t sum=0;
    if (!f)return 1;
    /* Prime SDL's lazy dynamic API outside the measured region. */
    set_sdl_yuv_conversion_mode(f);set_sdl_yuv_conversion_mode(NULL);
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
    for (unsigned i=0;i<32768;i++) {
        f->format=pix[i&3];f->color_range=i&4?AVCOL_RANGE_JPEG:AVCOL_RANGE_MPEG;f->colorspace=spaces[(i>>3)&3];
        set_sdl_yuv_conversion_mode(f);sum+=SDL_GetYUVConversionMode();
        set_sdl_yuv_conversion_mode(NULL);sum+=SDL_GetYUVConversionMode();
    }
    CALLGRIND_STOP_INSTRUMENTATION;
    av_frame_free(&f);printf("32768 selects /32768 resets / sum=%" PRIu64 "\n",sum);return 0;
}
int main(int, char **);
int main(int argc, char **argv) { return s24_cost(); }
