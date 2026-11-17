/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"
#include "libavutil/threadmessage.h"
#if HAVE_THREADS && HAVE_PTHREADS
#include <pthread.h>
#endif

static void emit(int value) { fwrite(&value, sizeof(value), 1, stdout); }
static void require(int test) { if (!test) abort(); }
static AVThreadMessageQueue *queue;
static void second(void *item) { emit(1000 + *(int *)item); }
static void first(void *item)
{
    emit(*(int *)item);
    av_thread_message_queue_set_free_func(queue, second);
}

#if HAVE_THREADS && HAVE_PTHREADS
enum { producers = 3, per_producer = 257 };
static void *produce(void *arg)
{
    int base = (int)(intptr_t)arg * per_producer;
    for (int i = 0; i < per_producer; i++) {
        int item = base + i;
        require(!av_thread_message_queue_send(queue, &item, 0));
    }
    return NULL;
}

static void *waiter(void *send)
{
    int item = 0;
    int code = send ? av_thread_message_queue_send(queue, &item, 0)
                    : av_thread_message_queue_recv(queue, &item, 0);
    return (void *)(intptr_t)code;
}

static void concurrent(void)
{
    pthread_t threads[producers];
    int next[producers] = {0};
    require(!av_thread_message_queue_alloc(&queue, 2, sizeof(int)));
    for (int i = 0; i < producers; i++)
        require(!pthread_create(&threads[i], NULL, produce, (void *)(intptr_t)i));
    for (int i = 0; i < producers * per_producer; i++) {
        int value;
        require(!av_thread_message_queue_recv(queue, &value, 0));
        int producer = value / per_producer;
        require(producer >= 0 && producer < producers);
        require(value == producer * per_producer + next[producer]++);
    }
    for (int i = 0; i < producers; i++) {
        require(!pthread_join(threads[i], NULL));
        emit(next[i]);
    }
    for (int send = 0; send < 2; send++) {
        int code = send ? -42 : -43;
        if (send)
            for (int i = 0; i < 2; i++) require(!av_thread_message_queue_send(queue, &i, 0));
        for (int i = 0; i < producers; i++)
            require(!pthread_create(&threads[i], NULL, waiter, (void *)(intptr_t)send));
        if (send) av_thread_message_queue_set_err_send(queue, code);
        else av_thread_message_queue_set_err_recv(queue, code);
        for (int i = 0; i < producers; i++) {
            void *result;
            require(!pthread_join(threads[i], &result));
            require((intptr_t)result == code);
            emit((int)(intptr_t)result);
        }
    }
    av_thread_message_queue_free(&queue);
}
#endif

int main(int argc, char **argv)
{
    int v = 0;
    if (argc == 2 && !strcmp(argv[1], "--zero-width"))
        return av_thread_message_queue_alloc(&queue, 7, 0) != AVERROR(EINVAL);
    for (unsigned limit = 0; limit <= 512; limit++) {
        AVThreadMessageQueue *q = (void *)(uintptr_t)1;
        av_max_alloc(limit);
        int code = av_thread_message_queue_alloc(&q, 23, 5);
        emit(code);
        emit(q == (void *)(uintptr_t)1);
        if (!code) av_thread_message_queue_free(&q);
    }
    av_max_alloc(INT_MAX);
    emit(av_thread_message_queue_alloc(&queue, UINT_MAX, 128));
    int result = av_thread_message_queue_alloc(&queue, 3, sizeof(int));
    emit(result);
    if (result == AVERROR(ENOSYS)) {
        require(!queue);
        emit(av_thread_message_queue_nb_elems(NULL));
        emit(av_thread_message_queue_recv(NULL, &v, 0));
        emit(av_thread_message_queue_send(NULL, &v, 0));
        av_thread_message_queue_set_err_send(NULL, -1);
        av_thread_message_queue_set_err_recv(NULL, -1);
        av_thread_message_queue_set_free_func(NULL, second);
        av_thread_message_flush(NULL);
        av_thread_message_queue_free(&queue);
        return 0;
    }
    require(!result);
    emit(av_thread_message_queue_recv(queue, &v, AV_THREAD_MESSAGE_NONBLOCK));
    for (v = 0; v < 4; v++) emit(av_thread_message_queue_send(queue, &v, AV_THREAD_MESSAGE_NONBLOCK));
    av_thread_message_flush(queue);
    emit(av_thread_message_queue_nb_elems(queue));
    av_thread_message_queue_set_err_send(queue, 17);
    emit(av_thread_message_queue_send(queue, &v, 0));
    av_thread_message_queue_set_err_recv(queue, -13);
    for (int i = 0; i < 4; i++) {
        emit(av_thread_message_queue_recv(queue, &v, 0));
        emit(v);
    }
    av_thread_message_queue_set_err_send(queue, 0);
    av_thread_message_queue_set_err_recv(queue, 0);
    for (v = 9; v < 12; v++) require(!av_thread_message_queue_send(queue, &v, 0));
    require(!av_thread_message_queue_recv(queue, &v, 0));
    v = 21;
    require(!av_thread_message_queue_send(queue, &v, 0));
    av_thread_message_queue_set_free_func(queue, first);
    av_thread_message_flush(queue);
    emit(av_thread_message_queue_nb_elems(queue));
    require(!av_thread_message_queue_send(queue, &v, 0));
    av_thread_message_queue_free(&queue);
    require(!queue);
    av_thread_message_queue_free(&queue);
#if HAVE_THREADS && HAVE_PTHREADS
    concurrent();
#endif
    return ferror(stdout);
}
