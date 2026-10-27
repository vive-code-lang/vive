#ifndef VIVE_PLAY_COLOR_H
#define VIVE_PLAY_COLOR_H
#include <stdbool.h>
#include <stdint.h>
struct PlayColor;
/* A packed progressive YUV420P picture enters at y, followed by u and v.
 * rgb remains owned by this display converter until its next render. */
struct PlayColor *play_color_open(int width,int height,int chroma_width,int chroma_height,unsigned range);
bool play_color_frame(struct PlayColor *,const uint8_t *y,const uint8_t **rgb,int *pitch);
void play_color_close(struct PlayColor *);
#endif
