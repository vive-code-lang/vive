/* Test observer: read back the real Vulkan target before submitting it.
 * Drivers lacking transfer-source usage render a second, readable target. */
static pl_gpu observed_gpu;
static int64_t observed_pts;

static bool observed_map(pl_gpu gpu, struct pl_frame *out, const struct pl_avframe_params *params)
{
    observed_gpu = gpu;
    observed_pts = params->frame->pts;
    return pl_map_avframe_ex(gpu, out, params);
}
static bool observed_render(pl_renderer renderer, const struct pl_frame *image,
                            const struct pl_frame *target, const struct pl_render_params *params)
{
    bool ok = pl_render_image(renderer, image, target, params);
    const char *path = getenv("VIVE_FFPLAY_PIXELS");
    if (!ok || !path) return ok;
    pl_tex source = target->planes[0].texture, copy = NULL;
    const int w=source->params.w, h=source->params.h;
    const char *route="direct";
    if (!source->params.host_readable) {
        bool can_copy=source->params.blit_src;
        copy=pl_tex_create(observed_gpu,pl_tex_params(.w=w,.h=h,.format=source->params.format,
                                  .blit_dst=true,.renderable=!can_copy,.host_readable=true));
        if (!copy) abort();
        if (can_copy) {
            route="swapchain-blit";
            pl_tex_blit(observed_gpu,pl_tex_blit_params(.src=source,.dst=copy,
                .src_rc={0,0,0,w,h,1},.dst_rc={0,0,0,w,h,1},.sample_mode=PL_TEX_SAMPLE_NEAREST));
        } else {
            route="repeat-render";
            pl_tex_clear(observed_gpu,copy,(const float[]){0,0,0,0});
            struct pl_frame mirror=*target;
            mirror.planes[0].texture=copy;
            if (!pl_render_image(renderer,image,&mirror,params)) abort();
        }
        source=copy;
    }
    size_t size=(size_t)w*h*source->params.format->texel_size;
    void *pixels=malloc(size);
    if (!pixels || !pl_tex_download(observed_gpu,pl_tex_transfer_params(.tex=source,.ptr=pixels))) abort();
    FILE *out=fopen(path,"ab");
    if (!out) abort();
    fprintf(out,"%" PRId64 " %s %d %d %s %zu\n",observed_pts,route,w,h,source->params.format->name,size);
    if (fwrite(pixels,1,size,out)!=size) abort();
    fclose(out);free(pixels);
    if (copy) pl_tex_destroy(observed_gpu,&copy);
    return true;
}
#define pl_map_avframe_ex(g,o,p) observed_map(g,o,p)
#define pl_render_image(r,i,t,p) observed_render(r,i,t,p)
