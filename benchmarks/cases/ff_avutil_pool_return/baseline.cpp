// SPDX-License-Identifier: LGPL-2.1-or-later
#include "pool.h"
extern "C" bool put(uint64_t handle,uint64_t *out) {
    auto *e=reinterpret_cast<AvEntry*>(handle);auto *p=e->pool;
    if(pthread_mutex_lock(p->mutex))return false;
    e->next=p->head;p->head=e;
    if(pthread_mutex_unlock(p->mutex))return false;
    if(__atomic_fetch_sub(&p->references,1,__ATOMIC_ACQ_REL)==1) {
        while(auto *cached=av_pop(p)) {++*cached->drops;free(cached->bytes);free(cached);}
        pthread_mutex_destroy(p->mutex);++*p->closed;free(p->mutex);free(p);
    }
    *out=0;return true;
}
