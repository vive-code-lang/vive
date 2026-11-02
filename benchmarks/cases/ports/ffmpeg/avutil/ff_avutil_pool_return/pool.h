/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
typedef struct AvPool AvPool;
typedef struct AvEntry { AvPool *pool; struct AvEntry *next; uint8_t *bytes; uint64_t *drops; } AvEntry;
struct AvPool { pthread_mutex_t *mutex; AvEntry *head; uint32_t references; uint64_t *closed; };
static inline AvEntry *av_pop(AvPool *pool) { AvEntry *e=pool->head;if(e)pool->head=e->next;return e; }
