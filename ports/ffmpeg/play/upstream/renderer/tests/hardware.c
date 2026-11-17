/* Exercise the public FFplay renderer against the configured native driver. */
#define SDL_MAIN_HANDLED
#include <SDL.h>
#include "libavutil/dict.h"
#include "libavutil/error.h"
#include "libavutil/frame.h"
#include "libavutil/hwcontext.h"
#include "libavutil/hwcontext_vulkan.h"
#include "libavutil/log.h"
#include "ffplay_renderer.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static AVFrame *software(void)
{
    AVFrame *f=av_frame_alloc();
    if(!f) return NULL;
    f->width=64; f->height=48; f->format=AV_PIX_FMT_NV12;
    f->color_range=AVCOL_RANGE_JPEG; f->colorspace=AVCOL_SPC_BT709;
    if(av_frame_get_buffer(f,32)<0) {av_frame_free(&f);return NULL;}
    for(int y=0;y<f->height;y++) for(int x=0;x<f->width;x++)
        f->data[0][y*f->linesize[0]+x]=16+(x*9+y*17)%217;
    for(int y=0;y<f->height/2;y++) for(int x=0;x<f->width;x+=2) {
        f->data[1][y*f->linesize[1]+x]=61+x;
        f->data[1][y*f->linesize[1]+x+1]=178-y;
    }
    return f;
}
static int show(VkRenderer *r,AVFrame *f,const char *name)
{
    RenderParams p={.target_rect={3,2,57,43},.video_background_color={35,129,219,71}};
    for(int mode=0;mode<=2;mode++) {
        p.video_background_type=(enum VideoBackgroundType)mode;
        int status=vk_renderer_display(r,f,&p);
        printf("display %s %d %d\n",name,mode,status);
        if(status<0) return status;
    }
    return 0;
}
int main(int argc,char **argv)
{
    if(argc!=2)return 2;
    setbuf(stdout,NULL);SDL_SetMainReady();av_log_set_level(AV_LOG_WARNING);
    if(SDL_Init(SDL_INIT_VIDEO|SDL_INIT_TIMER)){fprintf(stderr,"SDL: %s\n",SDL_GetError());return 2;}
    SDL_Window *w=SDL_CreateWindow("Vive Vulkan qualification",SDL_WINDOWPOS_UNDEFINED,SDL_WINDOWPOS_UNDEFINED,
                                   64,48,SDL_WINDOW_HIDDEN|SDL_WINDOW_VULKAN);
    if(!w){fprintf(stderr,"window: %s\n",SDL_GetError());SDL_Quit();return 2;}
    VkRenderer *r=vk_get_renderer();if(!r){SDL_DestroyWindow(w);SDL_Quit();return 2;}
    AVDictionary *options=NULL;av_dict_set(&options,"create_by_placebo",argv[1],0);
    int status=vk_renderer_create(r,w,options);av_dict_free(&options);
    printf("create %d\n",status);
    AVFrame *sw=NULL,*gpu=NULL;AVBufferRef *pool=NULL,*borrowed=NULL;
    if(status<0)goto done;
    status=vk_renderer_get_hw_dev(r,&borrowed);
    printf("device %d\n",status);if(status<0||!borrowed)goto done;
    AVHWDeviceContext *dev=(AVHWDeviceContext*)borrowed->data;
    AVVulkanDeviceContext *vk=dev->hwctx;
    PFN_vkGetPhysicalDeviceProperties properties=(PFN_vkGetPhysicalDeviceProperties)vk->get_proc_addr(vk->inst,"vkGetPhysicalDeviceProperties");
    VkPhysicalDeviceProperties info;properties(vk->phys_dev,&info);printf("GPU %s\n",info.deviceName);
    status=vk_renderer_resize(r,64,48);printf("resize %d\n",status);if(status<0)goto done;
    sw=software();if(!sw){status=AVERROR(ENOMEM);goto done;}
    status=show(r,sw,"cpu");if(status<0)goto done;
    pool=av_hwframe_ctx_alloc(borrowed);if(!pool){status=AVERROR(ENOMEM);goto done;}
    AVHWFramesContext *fc=(AVHWFramesContext*)pool->data;
    fc->width=sw->width;fc->height=sw->height;fc->format=AV_PIX_FMT_VULKAN;fc->sw_format=sw->format;
    status=av_hwframe_ctx_init(pool);printf("pool %d\n",status);if(status<0)goto done;
    gpu=av_frame_alloc();if(!gpu){status=AVERROR(ENOMEM);goto done;}
    status=av_hwframe_get_buffer(pool,gpu,0);printf("image %d\n",status);if(status<0)goto done;
    status=av_hwframe_transfer_data(gpu,sw,0);printf("upload %d\n",status);if(status<0)goto done;
    av_frame_copy_props(gpu,sw);status=show(r,gpu,"vk");
done:
    av_frame_free(&gpu);av_buffer_unref(&pool);av_frame_free(&sw);vk_renderer_destroy(r);
    SDL_DestroyWindow(w);SDL_Quit();return status<0;
}
