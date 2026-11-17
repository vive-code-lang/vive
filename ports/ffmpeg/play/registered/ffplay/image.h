/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

typedef struct FFplayImage {
    ColorDisplay color;
    BitmapUpload bitmap;
} FFplayImage;

static FFplayImage *image_frame(uint64_t handle)
{
    return (FFplayImage *)(uintptr_t)handle;
}

bool vive_ffplay_image_begin(uint64_t handle)
{
    ColorDisplay *display = &image_frame(handle)->color;
    display->picture = frame_queue_peek_last(&display->state->pictq);
    return true;
}

bool vive_ffplay_image_layout(uint64_t handle)
{
    ColorDisplay *display = &image_frame(handle)->color;
    VideoState *is = display->state;
    Frame *vp = display->picture;
    calculate_display_rect(display->rect, is->xleft, is->ytop, is->width, is->height,
                           vp->width, vp->height, vp->sar);
    return true;
}

bool vive_ffplay_image_vulkan(void)
{
    return vk_renderer != NULL;
}

bool vive_ffplay_image_render_vulkan(uint64_t handle)
{
    ColorDisplay *display = &image_frame(handle)->color;
    vk_renderer_display(vk_renderer, display->picture->frame, &display->state->render_params);
    return true;
}

bool vive_ffplay_image_subtitles(uint64_t handle)
{
    return image_frame(handle)->bitmap.is->subtitle_st != NULL;
}

bool vive_ffplay_image_cue(uint64_t handle, uint64_t *video_pts, uint64_t *subtitle_pts, uint64_t *start)
{
    FFplayImage *image = image_frame(handle);
    FrameQueue *queue = &image->bitmap.is->subpq;
    Frame *sp;
    if (frame_queue_nb_remaining(queue) <= 0)
        return false;
    sp = image->bitmap.sp = frame_queue_peek(queue);
    *video_pts = av_double2int(image->color.picture->pts);
    *subtitle_pts = av_double2int(sp->pts);
    *start = sp->sub.start_display_time;
    return true;
}

bool vive_ffplay_image_bitmap(uint64_t handle, uint64_t *upload, uint64_t *done, uint64_t *width,
                             uint64_t *height, uint64_t *video_width, uint64_t *video_height)
{
    FFplayImage *image = image_frame(handle);
    const Frame *sp = image->bitmap.sp, *vp = image->color.picture;
    *upload = (uintptr_t)&image->bitmap;
    *done = sp->uploaded;
    *width = sp->width;
    *height = sp->height;
    *video_width = vp->width;
    *video_height = vp->height;
    return true;
}

bool vive_ffplay_image_color(uint64_t handle, uint64_t *display, uint64_t *uploaded)
{
    *display = (uintptr_t)&image_frame(handle)->color;
    *uploaded = image_frame(handle)->color.picture->uploaded;
    return true;
}

bool vive_ffplay_image_overlay_mode(uint64_t handle, uint64_t *state, uint64_t *onepass)
{
    *state = (uintptr_t)image_frame(handle)->bitmap.is;
    *onepass = USE_ONEPASS_SUBTITLE_RENDER;
    return true;
}

bool vive_ffplay_image_geometry(uint64_t handle, uint64_t *x, uint64_t *y, uint64_t *width,
                               uint64_t *height, uint64_t *source_width, uint64_t *source_height,
                               uint64_t *count)
{
    FFplayImage *image = image_frame(handle);
    const SDL_Rect *rect = image->color.rect;
    const Frame *sp = image->bitmap.sp;
    *x = rect->x;
    *y = rect->y;
    *width = rect->w;
    *height = rect->h;
    *source_width = sp->width;
    *source_height = sp->height;
    *count = sp->sub.num_rects;
    return true;
}

bool vive_ffplay_image_rectangle(uint64_t handle, uint64_t index, uint64_t *x, uint64_t *y,
                                uint64_t *width, uint64_t *height)
{
    const AVSubtitleRect *rect = image_frame(handle)->bitmap.sp->sub.rects[index];
    *x = rect->x;
    *y = rect->y;
    *width = rect->w;
    *height = rect->h;
    return true;
}

bool vive_ffplay_image_render_rect(uint64_t handle, uint64_t index, uint64_t x, uint64_t y,
                                  uint64_t width, uint64_t height)
{
    BitmapUpload *s = &image_frame(handle)->bitmap;
    SDL_Rect target = { (int)x, (int)y, (int)width, (int)height };
    SDL_RenderCopy(renderer, s->is->sub_texture, (SDL_Rect *)s->sp->sub.rects[index], &target);
    return true;
}
