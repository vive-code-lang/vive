/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The Vulkan renderer is an optional shared library. Observe the frame and
 * layout that FFplay hands it, including when that renderer refuses a frame. */
static AVFrame *expected_frame;
static int vulkan_draws;

int ffplay_probe_vulkan(VkRenderer *vk, AVFrame *frame, RenderParams *params)
{
    if (vk != vk_renderer || frame != expected_frame)
        abort();
    printf("vulkan %d %d %d %d %d\n", vulkan_draws, params->target_rect.x,
           params->target_rect.y, params->target_rect.w, params->target_rect.h);
    return vulkan_draws++ & 1 ? AVERROR(EINVAL) : 0;
}

static SDL_Texture *pattern(int width, int height, int seed)
{
    uint8_t *pixels = av_malloc(width * height * 4);
    SDL_Texture *texture = SDL_CreateTexture(renderer, SDL_PIXELFORMAT_RGBA32, SDL_TEXTUREACCESS_STATIC, width, height);
    if (!texture || !pixels)
        abort();
    for (int i = 0; i < width * height; i++) {
        pixels[4*i] = i + seed;
        pixels[4*i+1] = (i % width) * seed;
        pixels[4*i+2] = (i / width) * 11;
        pixels[4*i+3] = 255;
    }
    if (SDL_UpdateTexture(texture, NULL, pixels, width * 4))
        abort();
    av_free(pixels);
    return texture;
}

int main(void)
{
    static VideoState is;
    AVFormatContext *context = avformat_alloc_context();
    Frame *video = &is.pictq.queue[0], *subtitle = &is.subpq.queue[0];
    AVSubtitleRect a = { .x = 1, .y = 0, .w = 7, .h = 4 };
    AVSubtitleRect b = { .x = 9, .y = 6, .w = 7, .h = 6 };
    AVSubtitleRect *rects[] = { &a, &b };
    if (SDL_Init(SDL_INIT_VIDEO))
        return 1;
    window = SDL_CreateWindow("FFplay image", 0, 0, 37, 29, 0);
    renderer = window ? SDL_CreateRenderer(window, -1, SDL_RENDERER_SOFTWARE) : NULL;
    if (!renderer)
        return 2;
    video->frame = expected_frame = av_frame_alloc();
    video->frame->format = AV_PIX_FMT_BGRA;
    video->width = 9;
    video->height = 7;
    video->uploaded = 1;
    video->pts = 0.25;
    is.pictq.size = is.pictq.max_size = 1;
    is.vid_texture = pattern(9, 7, 7);
    is.subtitle_st = avformat_new_stream(context, NULL);
    is.subpq.size = is.subpq.max_size = 1;
    is.sub_texture = pattern(17, 13, 31);
    subtitle->width = 17;
    subtitle->height = 13;
    subtitle->uploaded = 1;
    subtitle->sub.num_rects = FF_ARRAY_ELEMS(rects);
    subtitle->sub.rects = rects;
    for (int i = 0; i < 14; i++) {
        uint8_t pixels[37 * 29 * 4];
        is.xleft = (i % 4) - 1;
        is.ytop = i % 3;
        is.width = 37 - i % 8;
        is.height = 29 - i % 9;
        video->sar = (AVRational){ 1 + i % 3, 1 + i % 4 };
        subtitle->sub.start_display_time = i % 3 == 2 ? 251 : 250;
        vk_renderer = i & 1 ? (VkRenderer *)(uintptr_t)&is : NULL;
        SDL_SetRenderDrawColor(renderer, 3, 7, 14, 255);
        SDL_RenderClear(renderer);
        video_image_display(&is);
        if (SDL_RenderReadPixels(renderer, NULL, SDL_PIXELFORMAT_RGBA32, pixels, 37 * 4))
            return 3;
        if (fwrite(pixels, 1, sizeof(pixels), stdout) != sizeof(pixels))
            return 4;
    }
    SDL_DestroyTexture(is.sub_texture);
    SDL_DestroyTexture(is.vid_texture);
    SDL_DestroyRenderer(renderer);
    SDL_DestroyWindow(window);
    SDL_Quit();
    av_frame_free(&video->frame);
    avformat_free_context(context);
    return vulkan_draws == 7 ? 0 : 5;
}
