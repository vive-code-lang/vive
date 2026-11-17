#ifndef VIVE_PLAY_DEVICE_H
#define VIVE_PLAY_DEVICE_H
#include "pull.h"

/* The Surface controller borrows a frame by its input handle. Its samples
 * stay valid until the controller asks that input for the next packet. */
struct PlayInput { struct PlayPull pull; struct PlayPacket packet; };
void play_interrupt(int signal);
bool vive_play_audio_run(uint64_t device,uint64_t source,uint64_t input,uint64_t rate,
                         uint64_t packet,uint64_t align,uint64_t start,uint64_t duration,
                         uint64_t autoexit,uint64_t stats,uint64_t seekable);
bool vive_play_video_run(uint64_t video,uint64_t input,uint64_t fn,uint64_t fd,uint64_t start,
                         uint64_t duration,uint64_t autoexit,uint64_t stats,uint64_t seekable);
#endif
