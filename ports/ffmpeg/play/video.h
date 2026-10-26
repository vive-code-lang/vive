#ifndef VIVE_PLAY_VIDEO_H
#define VIVE_PLAY_VIDEO_H
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <signal.h>
/* The SDL renderer is initialized by the caller. Playback owns its window and frames. */
int play_video(FILE *file, const char *name, uint64_t start, uint64_t duration,
               bool autoexit, bool stats, volatile sig_atomic_t *interrupted);
#endif
