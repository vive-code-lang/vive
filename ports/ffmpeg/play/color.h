#ifndef VIVE_PLAY_COLOR_H
#define VIVE_PLAY_COLOR_H
#include <SDL.h>
#include <stdbool.h>
#include <stdint.h>
struct PlayColor;
/* Submit one packed progressive YUV420P frame to its streaming SDL texture. */
struct PlayColor *play_color_open(int width,int height,int chroma_width,int chroma_height,unsigned range);
bool play_color_upload(struct PlayColor *,SDL_Texture *,const uint8_t *frame,size_t bytes);
void play_color_close(struct PlayColor *);
#endif
