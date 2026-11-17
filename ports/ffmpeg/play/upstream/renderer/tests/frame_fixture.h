#include <fenv.h>
/* Appended after the native or registered functions so both exercise display(). */
int run_frame_case(const char *name)
{
    frame_case=name;
    if(scenario("round-up"))fesetround(FE_UPWARD);
    if(scenario("round-down"))fesetround(FE_DOWNWARD);
    if(scenario("round-zero"))fesetround(FE_TOWARDZERO);
    if(scenario("round-nearest"))fesetround(FE_TONEAREST);
    RendererContext ctx={.api.class=&vulkan_renderer_class};
    struct pl_vulkan_t vk={0};ctx.placebo_vulkan=&vk;
    ctx.vk_frame=av_frame_alloc();AVFrame *src=av_frame_alloc();
    src->width=32;src->height=18;src->format=AV_PIX_FMT_CUDA;src->pts=419;
    if(scenario("software"))src->format=AV_PIX_FMT_NV12;
    else {src->hw_frames_ctx=fake_pool(); if(scenario("already-vulkan"))src->format=AV_PIX_FMT_VULKAN;}
    if(scenario("cached")||scenario("replace")) {
        ctx.hw_frame_ref=fake_pool();AVHWFramesContext *c=(void*)ctx.hw_frame_ref->data;
        c->width=scenario("cached")?32:128;c->height=18;c->initial_pool_size=77;
        ctx.transfer_formats=av_malloc_array(2,sizeof(*ctx.transfer_formats));
        ctx.transfer_formats[0]=AV_PIX_FMT_CUDA;ctx.transfer_formats[1]=AV_PIX_FMT_NONE;
        old_formats=ctx.transfer_formats;
    }
    RenderParams p={.target_rect={-7,3,29,11},.video_background_type=VIDEO_BACKGROUND_COLOR,
                    .video_background_color={254,128,1,71}};
    if(scenario("tiles"))p.video_background_type=VIDEO_BACKGROUND_TILES;
    if(scenario("transparent"))p.video_background_type=VIDEO_BACKGROUND_NONE;
    int rc=display(&ctx.api,src,&p);printf("result %d format %d pts %"PRId64"\n",rc,src->format,src->pts);
    if(scenario("retry")) {
        recovered=1;puts("retry");
        rc=display(&ctx.api,src,&p);printf("result %d format %d pts %"PRId64"\n",rc,src->format,src->pts);
    }
    printf("release previous list %d\n",discarded_formats);
    if(old_formats && !discarded_formats && old_formats!=ctx.transfer_formats)av_free(old_formats);
    av_frame_free(&src);av_frame_free(&ctx.vk_frame);av_buffer_unref(&ctx.hw_frame_ref);
    av_hwframe_constraints_free(&ctx.constraints);av_free(ctx.transfer_formats);
    return 0;
}
