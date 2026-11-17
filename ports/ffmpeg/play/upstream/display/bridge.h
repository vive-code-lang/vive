/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c, Copyright (c) 2003 Fabrice Bellard. */
#ifndef VIVE_FFPLAY_DISPLAY_BRIDGE_H
#define VIVE_FFPLAY_DISPLAY_BRIDGE_H
#include "vive_ffplay_display.h"
#define FVD_T(h) ((SDL_Texture *)(uintptr_t)(h))
#define FVD_F(h) ((AVFrame *)(uintptr_t)(h))

bool ffplay_display_draw_box(uint64_t x,uint64_t y,uint64_t w,uint64_t h) {
    SDL_Rect rect={(int)x,(int)y,(int)w,(int)h};
    SDL_RenderFillRect(renderer,&rect);return true;
}
bool ffplay_display_constants(uint64_t *red,uint64_t *red1,uint64_t *blue,uint64_t *blue1,
                              uint64_t *none,uint64_t *blend,uint64_t *unknown,uint64_t *iyuv,
                              uint64_t *argb,uint64_t *count) {
    *red=AV_PIX_FMT_RGB32;*red1=AV_PIX_FMT_RGB32_1;*blue=AV_PIX_FMT_BGR32;*blue1=AV_PIX_FMT_BGR32_1;
    *none=SDL_BLENDMODE_NONE;*blend=SDL_BLENDMODE_BLEND;*unknown=SDL_PIXELFORMAT_UNKNOWN;
    *iyuv=SDL_PIXELFORMAT_IYUV;*argb=SDL_PIXELFORMAT_ARGB8888;*count=FF_ARRAY_ELEMS(sdl_texture_format_map);
    return true;
}
bool ffplay_display_map(uint64_t i,uint64_t *codec,uint64_t *texture) {
    *codec=sdl_texture_format_map[i].format;*texture=sdl_texture_format_map[i].texture_fmt;return true;
}
bool ffplay_display_handle(uint64_t h,uint64_t *out) {
    *out=(uintptr_t)*(SDL_Texture **)(uintptr_t)h;return true;
}
bool ffplay_display_dimensions(uint64_t h,uint64_t *format,uint64_t *width,uint64_t *height) {
    Uint32 fmt;int access,w,hgt;
    if (SDL_QueryTexture(FVD_T(h),&fmt,&access,&w,&hgt)<0) return false;
    *format=fmt;*width=w;*height=hgt;return true;
}
bool ffplay_display_destroy(uint64_t h) { SDL_DestroyTexture(FVD_T(h));return true; }
bool ffplay_display_create(uint64_t slot,uint64_t fmt,uint64_t width,uint64_t height,uint64_t *out) {
    SDL_Texture **t=(SDL_Texture **)(uintptr_t)slot;
    *t=SDL_CreateTexture(renderer,(Uint32)fmt,SDL_TEXTUREACCESS_STREAMING,(int)width,(int)height);
    *out=(uintptr_t)*t;return true;
}
bool ffplay_display_blend(uint64_t h,uint64_t mode) {
    return SDL_SetTextureBlendMode(FVD_T(h),(SDL_BlendMode)mode)>=0;
}
bool ffplay_display_lock(uint64_t h,uint64_t *address,uint64_t *stride) {
    void *pixels;int pitch;
    if (SDL_LockTexture(FVD_T(h),NULL,&pixels,&pitch)<0) return false;
    *address=(uintptr_t)pixels;*stride=pitch;return true;
}
bool ffplay_display_clear(uint64_t address,uint64_t bytes) {
    memset((void *)(uintptr_t)address,0,(size_t)bytes);return true;
}
bool ffplay_display_unlock(uint64_t h) { SDL_UnlockTexture(FVD_T(h));return true; }
bool ffplay_display_log(uint64_t w,uint64_t h,uint64_t format) {
    av_log(NULL,AV_LOG_VERBOSE,"Created %dx%d texture with %s.\n",(int)w,(int)h,SDL_GetPixelFormatName((Uint32)format));
    return true;
}
bool ffplay_display_plane(uint64_t h,uint64_t index,uint64_t *data,uint64_t *stride) {
    AVFrame *f=FVD_F(h);*data=(uintptr_t)f->data[index];*stride=(uint64_t)(int64_t)f->linesize[index];return true;
}
bool ffplay_display_update(uint64_t h,uint64_t data,uint64_t stride,uint64_t *code) {
    *code=(uint64_t)(int64_t)SDL_UpdateTexture(FVD_T(h),NULL,(void *)(uintptr_t)data,(int)stride);return true;
}
bool ffplay_display_update_yuv(uint64_t h,uint64_t y,uint64_t ys,uint64_t u,uint64_t us,uint64_t v,uint64_t vs,uint64_t *code) {
    *code=(uint64_t)(int64_t)SDL_UpdateYUVTexture(FVD_T(h),NULL,(const Uint8 *)(uintptr_t)y,(int)ys,
                                (const Uint8 *)(uintptr_t)u,(int)us,(const Uint8 *)(uintptr_t)v,(int)vs);
    return true;
}
bool ffplay_display_mixed(void) {
    av_log(NULL,AV_LOG_ERROR,"Mixed negative and positive linesizes are not supported.\n");return true;
}
#undef FVD_T
#undef FVD_F
#endif
