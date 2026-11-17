#include "libavutil/intfloat.h"
/* Real FFplay frame controller, with deterministic foreign-image and display results. */
static const char *frame_case;
static int attempts, recovered;
static enum AVPixelFormat *old_formats;
static int discarded_formats;

static int scenario(const char *s) { return !strcmp(frame_case,s); }

static AVBufferRef *fake_pool(void)
{
    AVBufferRef *ref=av_buffer_allocz(sizeof(AVHWFramesContext)+sizeof(AVVulkanFramesContext));
    if (!ref) abort();
    AVHWFramesContext *f=(void *)ref->data;f->hwctx=ref->data+sizeof(*f);f->sw_format=AV_PIX_FMT_NV12;
    return ref;
}
static AVHWFramesConstraints *fake_constraints(AVBufferRef *ref,const void *config)
{
    puts("constraints");
    if(scenario("constraints-error"))return NULL;
    AVHWFramesConstraints *c=av_mallocz(sizeof(*c));
    if(!c)abort();
    if(scenario("small-maximum"))c->max_width=8;
    if(scenario("large-minimum"))c->min_height=256;
    if(!scenario("any-format")) {
        c->valid_sw_formats=av_malloc_array(2,sizeof(*c->valid_sw_formats));
        c->valid_sw_formats[0]=scenario("incompatible-format")?AV_PIX_FMT_YUV420P:AV_PIX_FMT_NV12;
        c->valid_sw_formats[1]=AV_PIX_FMT_NONE;
    }
    return c;
}
static AVBufferRef *new_pool(AVBufferRef *device) { puts("new pool");return scenario("allocate-error")?NULL:fake_pool(); }
static int pool_init(AVBufferRef *ref)
{
    AVHWFramesContext *f=(void *)ref->data;AVVulkanFramesContext *vk=f->hwctx;
    printf("init pool %d %d %d %d\n",f->width,f->height,f->sw_format,!!(vk->flags&AV_VK_FRAME_FLAG_DISABLE_MULTIPLANE));
    if(scenario("retry") && !recovered)return AVERROR(EIO);
    f->initial_pool_size=77;return 0;
}
static int transfer_formats(AVBufferRef *ref,enum AVHWFrameTransferDirection dir,enum AVPixelFormat **out,int flags)
{
    puts("transfer list");
    if(scenario("no-transfer-list"))return AVERROR(ENOSYS);
    *out=av_malloc_array(2,sizeof(**out));
    (*out)[0]=scenario("incompatible-transfer")?AV_PIX_FMT_RGBA:AV_PIX_FMT_CUDA;(*out)[1]=AV_PIX_FMT_NONE;
    return 0;
}
static void test_freep(void *address)
{
    if(old_formats && *(void **)address==old_formats)discarded_formats++;
    av_freep(address);
}
static int transfer_buffer(AVBufferRef *ref,AVFrame *dst,int flags)
{
    puts("buffer");dst->hw_frames_ctx=av_buffer_ref(ref);dst->format=AV_PIX_FMT_VULKAN;return 0;
}
static int transfer_result(AVFrame *dst,const AVFrame *src,int map)
{
    int hw=dst->hw_frames_ctx!=NULL;attempts++;
    printf("%s %s\n",map?"map":"transfer",hw?"hardware":"software");
    if(hw && ((AVHWFramesContext*)dst->hw_frames_ctx->data)->initial_pool_size!=77)return AVERROR(EINVAL);
    if(map && hw && scenario("bad-map"))return AVERROR(EIO);
    if(!map && hw && scenario("bad-transfer"))return AVERROR(EIO);
    if(map && hw && (scenario("hw-transfer")||scenario("cpu-map")||scenario("cpu-transfer")||scenario("all-unsupported")
        ||scenario("bad-transfer")||scenario("no-transfer-list")||scenario("incompatible-transfer")))return AVERROR(ENOSYS);
    if(!map && hw && (scenario("cpu-map")||scenario("cpu-transfer")||scenario("all-unsupported")))return AVERROR(ENOSYS);
    if(map && !hw && (scenario("cpu-transfer")||scenario("all-unsupported")))return AVERROR(ENOSYS);
    if(!map && !hw && scenario("all-unsupported"))return AVERROR(ENOSYS);
    dst->width=src->width;dst->height=src->height;
    dst->format=hw?AV_PIX_FMT_VULKAN:AV_PIX_FMT_NV12;
    return 0;
}
static int copy_props(AVFrame *dst,const AVFrame *src)
{
    puts("props");return scenario("bad-properties")?AVERROR(ENOMEM):av_frame_copy_props(dst,src);
}
static bool fake_map_image(struct pl_frame *f)
{
    puts("map display");f->repr.alpha=PL_ALPHA_INDEPENDENT;return !scenario("bad-image");
}
static bool fake_render(const struct pl_frame *src,const struct pl_frame *target,const struct pl_render_params *p)
{
    printf("draw %08x %08x %08x %08x bg %d tile %d color %08x %08x %08x %08x alpha %d\n",
        av_float2int(target->crop.x0),av_float2int(target->crop.y0),av_float2int(target->crop.x1),av_float2int(target->crop.y1),
        p->background,p->tile_size,av_float2int(p->background_color[0]),av_float2int(p->background_color[1]),
        av_float2int(p->background_color[2]),av_float2int(p->background_transparency),src->repr.alpha);
    return !scenario("bad-render");
}
#define av_hwdevice_get_hwframe_constraints(r,c) fake_constraints(r,c)
#define av_hwframe_ctx_alloc(r) new_pool(r)
#define av_hwframe_ctx_init(r) pool_init(r)
#define av_hwframe_transfer_get_formats(r,d,o,f) transfer_formats(r,d,o,f)
#define av_freep(a) test_freep(a)
#define av_hwframe_get_buffer(r,d,f) transfer_buffer(r,d,f)
#define av_hwframe_map(d,s,f) transfer_result(d,s,1)
#define av_hwframe_transfer_data(d,s,f) transfer_result(d,s,0)
#define av_frame_copy_props(d,s) copy_props(d,s)
#define pl_map_avframe_ex(g,f,p) fake_map_image(f)
#define pl_color_space_from_avframe(h,f) ((void)0)
#define pl_swapchain_colorspace_hint(c,h) ((void)puts("hint"))
#define pl_swapchain_start_frame(c,f) (puts("start swap"),!scenario("bad-start"))
#define pl_frame_from_swapchain(t,s) ((void)puts("target"))
#define pl_render_image(r,i,t,p) fake_render(i,t,p)
#define pl_swapchain_submit_frame(s) (puts("submit"),!scenario("bad-submit"))
#define pl_swapchain_swap_buffers(s) ((void)puts("swap"))
#define pl_unmap_avframe(g,f) ((void)puts("unmap"))
int run_frame_case(const char *name);
