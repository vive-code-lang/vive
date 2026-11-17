/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Link stock or checked FFplay. Emit the observable rectangles, pixel formats
 * and texture transitions for the differential runner. */
int ffplay_program_main(int, char **);
#define main ffplay_program_main
#include VIVE_FFPLAY_SOURCE
#undef main
#include <assert.h>

static void image(SDL_Texture **texture, enum AVPixelFormat format, unsigned invert)
{
    AVFrame *frame = av_frame_alloc();
    assert(frame);
    frame->format = format;
    frame->width = 17;
    frame->height = 13;
    assert(av_frame_get_buffer(frame, 0) == 0);
    for (int p = 0; p < (format == AV_PIX_FMT_YUV420P ? 3 : 1); p++) {
        int rows = p ? 7 : 13;
        for (int y = 0; y < rows; y++)
            for (int x = 0; x < frame->linesize[p]; x++)
                frame->data[p][y * frame->linesize[p] + x] = (uint8_t)(17 + 43 * p + 11 * y + 3 * x);
        if (invert & (1u << p)) {
            frame->data[p] += (rows - 1) * frame->linesize[p];
            frame->linesize[p] = -frame->linesize[p];
        }
    }
    int rc = upload_texture(texture, frame);
    printf("upload %d %u %d\n", format, invert, rc);
    if (rc == 0) {
        uint8_t pixels[17 * 13 * 4];
        assert(SDL_RenderCopy(renderer, *texture, NULL, NULL) == 0);
        assert(SDL_RenderReadPixels(renderer, NULL, SDL_PIXELFORMAT_RGBA32, pixels, 17 * 4) == 0);
        for (size_t i = 0; i < sizeof(pixels); i++) printf("%02x", pixels[i]);
        putchar('\n');
    }
    av_frame_free(&frame);
}

int main(void) {
    const int dims[][2]={{1,1},{2,3},{7,11},{31,18},{640,360},{1080,1920},{4095,2047}};
    const AVRational ratios[]={{0,0},{0,1},{1,1},{4,3},{16,9},{1,3},{-1,2},{-3,-2},{65537,65521},{INT_MAX,32771}};
    for(unsigned s=0;s<FF_ARRAY_ELEMS(dims);s++)
        for(unsigned p=0;p<FF_ARRAY_ELEMS(dims);p++)
            for(unsigned a=0;a<FF_ARRAY_ELEMS(ratios);a++) {
                SDL_Rect r;calculate_display_rect(&r,-17,13,dims[s][0],dims[s][1],dims[p][0],dims[p][1],ratios[a]);
                printf("r %d %d %d %d\n",r.x,r.y,r.w,r.h);
                screen_width=s%2?dims[s][0]:0;screen_height=s%3?dims[s][1]:0;
                set_default_window_size(dims[p][0],dims[p][1],ratios[a]);
                printf("d %d %d\n",default_width,default_height);
            }
    for(int fmt=-1;fmt<=AV_PIX_FMT_NB;fmt++) {
        Uint32 texture;SDL_BlendMode mode;get_sdl_pix_fmt_and_blendmode(fmt,&texture,&mode);
        printf("f %d %u %d\n",fmt,texture,mode);
    }
    SDL_SetMainReady();assert(SDL_Init(SDL_INIT_VIDEO)==0);
    SDL_Window *window=SDL_CreateWindow("queue probe",0,0,17,13,0);assert(window);
    renderer=SDL_CreateRenderer(window,-1,0);assert(renderer);
    SDL_Texture *texture=NULL;
    for(int i=0;i<4;i++) {
        int w=i==3?15:17;Uint32 fmt=i==2?SDL_PIXELFORMAT_ARGB8888:SDL_PIXELFORMAT_BGR888;
        assert(realloc_texture(&texture,fmt,w,13,SDL_BLENDMODE_BLEND,i%2)==0);
        int actual_w,h;Uint32 actual_fmt;SDL_BlendMode mode;
        assert(SDL_QueryTexture(texture,&actual_fmt,NULL,&actual_w,&h)==0 && SDL_GetTextureBlendMode(texture,&mode)==0);
        printf("t %d %d %u %d\n",actual_w,h,actual_fmt,mode);
    }
    for (unsigned invert = 0; invert < 8; invert++) image(&texture, AV_PIX_FMT_YUV420P, invert);
    image(&texture, AV_PIX_FMT_BGRA, 0);
    image(&texture, AV_PIX_FMT_BGRA, 1);
    SDL_DestroyTexture(texture);SDL_DestroyRenderer(renderer);SDL_DestroyWindow(window);SDL_Quit();
    return 0;
}
