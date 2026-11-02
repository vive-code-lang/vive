/* Run the unchanged AVCodec timer inside the original image whose static archives were pruned. */
#include <stdio.h>
#include <stdlib.h>
extern int pcm24_timer_main(int, char **);
__attribute__((constructor)) static void observe(void) {
    char *args[] = {"pcm24_timing", getenv("VIVE_PCM24_DIRECTION"), getenv("VIVE_PCM24_SIZE"),
                    getenv("VIVE_PCM24_CYCLES"), NULL};
    int status = pcm24_timer_main(4, args);
    fflush(NULL);
    _Exit(status);
}
