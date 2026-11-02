#include "config.h"
/* A separate executable captures every complete software SDL presentation. */
#include <stdio.h>
#include <stdlib.h>
#include <SDL.h>
void __real_SDL_RenderPresent(SDL_Renderer *renderer);
void __wrap_SDL_RenderPresent(SDL_Renderer *renderer);
void __wrap_SDL_RenderPresent(SDL_Renderer *renderer) {
    int size[2];
    if (SDL_GetRendererOutputSize(renderer,&size[0],&size[1])<0) abort();
    size_t bytes=(size_t)size[0]*size[1]*4;
    unsigned char *rgba=malloc(bytes);
    if (!rgba || SDL_RenderReadPixels(renderer,NULL,SDL_PIXELFORMAT_RGBA32,rgba,size[0]*4)<0) abort();
    if (fwrite(size,sizeof(size),1,stdout)!=1 || fwrite(rgba,1,bytes,stdout)!=bytes) abort();
    free(rgba);
    __real_SDL_RenderPresent(renderer);
}
