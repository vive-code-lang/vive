#ifndef VIVE_NATIVE_PUBLICATION_H
#define VIVE_NATIVE_PUBLICATION_H

#include "runtime.h"
#include <pthread.h>
#if VIVE_OBSERVE
#include <stdio.h>
#endif

/* The three-bit publication counter has seven nonzero tickets. The reader
   can observe only ticket zero, whose release is the first publication. */
static struct {
    pthread_mutex_t mutex;
    pthread_cond_t ready;
    unsigned count;
    const char *first;
    const char *observed;
} vive_publication = {
    .mutex = PTHREAD_MUTEX_INITIALIZER,
    .ready = PTHREAD_COND_INITIALIZER
};

static bool vv_rt_publish(const char *decimal) {
    pthread_mutex_lock(&vive_publication.mutex);
    bool room = vive_publication.count < 7;
    if (room) {
        if (vive_publication.count == 0) {
            /* Payloads are immutable decimal literals, including Nat above u64. */
            vive_publication.first = decimal;
            pthread_cond_signal(&vive_publication.ready);
        }
        ++vive_publication.count;
    }
    pthread_mutex_unlock(&vive_publication.mutex);
    return room;
}

static bool vv_rt_acquire_publication(void) {
    pthread_mutex_lock(&vive_publication.mutex);
    while (!vive_publication.first)
        pthread_cond_wait(&vive_publication.ready, &vive_publication.mutex);
    pthread_mutex_unlock(&vive_publication.mutex);
    return true;
}

static void vv_rt_read_published(void) {
    vive_publication.observed = vive_publication.first;
}

#if VIVE_OBSERVE
static void vv_rt_publication_report(void) {
    printf(",\"publication\":%s", vive_publication.observed ? vive_publication.observed : "null");
}
#endif

#endif
