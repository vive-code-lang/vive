#include "bench.hpp"
#include "pool.h"
namespace {
using W=std::uint64_t;
using Put=bool(*)(W,W*);
struct Counters{W released=0,closed=0;};
AvPool *pool(Counters &c,unsigned refs) {
    auto *p=static_cast<AvPool*>(std::malloc(sizeof(AvPool)));
    *p={static_cast<pthread_mutex_t*>(std::malloc(sizeof(pthread_mutex_t))),nullptr,refs,&c.closed};
    bench::require(!pthread_mutex_init(p->mutex,nullptr),"pool mutex initialization failed");return p;
}
AvEntry *entry(AvPool *p,Counters &c) {
    auto *e=static_cast<AvEntry*>(std::malloc(sizeof(AvEntry)));
    *e={p,nullptr,static_cast<std::uint8_t*>(std::malloc(256)),&c.released};return e;
}
void put(Put f,AvEntry *e) {W result=UINT64_MAX;bench::require(f(reinterpret_cast<W>(e),&result)&&!result,"pool return refused");}
W last(Put f,W cached) {
    Counters c;auto *p=pool(c,1);auto *held=entry(p,c);
    for(W i=0;i<cached;++i){auto *e=entry(p,c);e->next=p->head;p->head=e;}
    put(f,held);bench::require(c.released==cached+1 && c.closed==1,"last pool return lost an entry or finalizer");return c.released;
}
}
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    auto f=reinterpret_cast<Put>(symbol);last(f,0);last(f,7);
    Counters c;auto *p=pool(c,2);auto *held=entry(p,c);
    put(f,held);require(p->head==held && p->references==1 && !c.closed && !c.released,"live pool failed to cache a returned entry");
    if(s.shape=="last") {p->head=nullptr;put(f,held);return measure(s,[&](W){return last(f,7);});}
    auto sample=measure(s,[&](W) {
        pthread_mutex_lock(p->mutex);auto *e=av_pop(p);__atomic_fetch_add(&p->references,1,__ATOMIC_RELAXED);
        pthread_mutex_unlock(p->mutex);put(f,e);return W(p->references);
    });
    p->head=nullptr;put(f,held);
    require(c.released==1 && c.closed==1,"pool close failed to release cached data");return sample;
}
