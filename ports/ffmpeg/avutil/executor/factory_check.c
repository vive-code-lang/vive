/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <stdio.h>
#include "libavutil/avassert.h"
#include "libavutil/executor.h"
#include "libavutil/mem.h"
#include "libavutil/thread.h"
#include "libavcodec/executor.h"

static int step,fail,born,joined,md,cd;
void *ve_mallocz(size_t sz) { if(++step==fail)return NULL; return av_mallocz(sz); }
void *ve_calloc(size_t n,size_t sz) { if(++step==fail)return NULL; return av_calloc(n,sz); }
int ve_mutex_init(pthread_mutex_t *m,const pthread_mutexattr_t *a)
{ if(++step==fail)return EAGAIN; return pthread_mutex_init(m,a); }
int ve_cond_init(pthread_cond_t *c,const pthread_condattr_t *a)
{ if(++step==fail)return EAGAIN; return pthread_cond_init(c,a); }
int ve_create(pthread_t *t,const pthread_attr_t *a,void*(*f)(void*),void*v)
{
    if(++step==fail)return EAGAIN;
    int rc=pthread_create(t,a,f,v);
    if(!rc)born++;
    return rc;
}
int ve_join(pthread_t t,void **r) { joined++;return pthread_join(t,r); }
int ve_mutex_destroy(pthread_mutex_t *m){md++;return pthread_mutex_destroy(m);}
int ve_cond_destroy(pthread_cond_t *c){cd++;return pthread_cond_destroy(c);}
static int ready(const AVTask *t,void *u){return 1;}
static int higher(const AVTask*a,const AVTask*b){return 0;}
static int pub(AVTask*t,void*l,void*u){return 0;}
static int ranked(FFTask*t,void*l,void*u){return 0;}
int main(void){
    int token=1;
    AVTaskCallbacks cb={&token,12,higher,ready,pub};
    FFTaskCallbacks ff={&token,12,3,ranked};
    for(int mode=0;mode<2;mode++){
        for(fail=1;fail<=9+mode;fail++){
            step=born=joined=md=cd=0;
            int success;
            if(mode){FFExecutor *e=ff_executor_alloc(&ff,3);success=!!e;ff_executor_free(&e);av_assert0(!e);}
            else{AVExecutor *e=av_executor_alloc(&cb,3);success=!!e;av_executor_free(&e);av_assert0(!e);}
            av_assert0(born==joined);
            printf("%d %d %d %d %d %d %d %d\n",mode,fail,success,step,born,joined,md,cd);
        }
    }
}
