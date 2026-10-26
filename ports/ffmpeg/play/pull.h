#ifndef VIVE_PLAY_PULL_H
#define VIVE_PLAY_PULL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/types.h>
#include <pthread.h>

/* data is owned by the source and remains valid until the next pull. A
 * zero-byte packet signals EOF. On a pipe one read can block without holding
 * the SDL event thread, and there is at most one outstanding packet. */
struct PlayPacket { const uint8_t *data; size_t bytes; uint64_t pts; };
typedef bool (*PlayRead)(void *,struct PlayPacket *);
enum PlayPoll { PLAY_ERROR, PLAY_PENDING, PLAY_READY };
struct PlayPull {
    pthread_t thread;
    pthread_mutex_t mutex;
    pthread_cond_t change;
    PlayRead read;
    void *source;
    struct PlayPacket packet;
    bool threaded, stop, ready, borrowed, ok;
};
bool play_pull_start(struct PlayPull *,PlayRead,void *,bool threaded);
enum PlayPoll play_pull_next(struct PlayPull *,struct PlayPacket *);
void play_pull_stop(struct PlayPull *);
ssize_t play_read(FILE *,void *,size_t,bool streaming);
#endif
