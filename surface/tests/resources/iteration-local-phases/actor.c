/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* New multi-generation finite callback observer. Not the singleton W17 actor.
   Script controls callback outcomes; all ledgers/events derive from actual calls. */
#include "actor.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
enum phase { ABSENT, CLEAN, DIRTY, UNCERTAIN, DEAD };
struct bytes { uint64_t v[2]; unsigned n; };
struct instance { enum phase phase; uint64_t handle; struct bytes queued,written,discarded,released; unsigned terminal,calls; };
struct event { unsigned kind,index; uint64_t handle,a,b,code; enum phase phase; bool ok; struct bytes written,discarded,released; };
static struct { unsigned script,opened,n; bool bad; struct instance instances[2]; struct event events[16]; } w;
static const char *phase_name(enum phase p) { switch(p) {case CLEAN:return "Clean";case DIRTY:return "Dirty";case UNCERTAIN:return "Uncertain";default:return "INVALID";} }
static struct event *event(unsigned kind,struct instance *p) {
    if(w.n==16) { w.bad=true;return NULL; }
    struct event *e=&w.events[w.n++];e->kind=kind;e->handle=p->handle;return e;
}
static struct instance *require(uint64_t h,enum phase phase) {
    if(h<100 || h>101 || w.instances[h-100].phase!=phase) {w.bad=true;return NULL;}
    return &w.instances[h-100];
}
void wp_begin(unsigned script) { memset(&w,0,sizeof(w));w.script=script;if(script>5)w.bad=true; }
bool wp_open(uint64_t index,uint64_t *handle,uint64_t *code) {
    *code=63;
    if(index>1 || index!=w.opened || w.instances[index].phase!=ABSENT) {w.bad=true;return false;}
    struct instance *p=&w.instances[index];p->phase=CLEAN;p->handle=100+index;++w.opened;
    *handle=p->handle;*code=0;struct event *e=event(0,p);
    if(e) {e->index=(unsigned)index;e->phase=CLEAN;e->ok=true;}return true;
}
bool wp_queue(uint64_t h,uint64_t a,uint64_t b,uint64_t *code) {
    *code=63;
    struct instance *p=require(h,CLEAN);if(!p)return false;
    if(a>255 || b>255) {w.bad=true;return false;}
    bool ok=!(h==101 && w.script==1);*code=0;
    if(ok) {p->queued=(struct bytes){{a,b},2};p->phase=DIRTY;}
    struct event *e=event(1,p);if(e) {e->a=a;e->b=b;e->ok=ok;e->phase=p->phase;}return ok;
}
bool wp_flush_outcome(uint64_t h,uint64_t *tag,uint64_t *code) {
    struct instance *p=require(h,DIRTY);if(!p)return false;
    unsigned script=h==101?w.script:0;*tag=0;*code=0;
    if(script==2) {*tag=1;*code=7;p->phase=DIRTY;p->written=(struct bytes){{p->queued.v[0]},1};}
    else if(script>=3) {*tag=2;*code=script==5?64:0;p->phase=UNCERTAIN;
        if(script!=5)p->written=(struct bytes){{p->queued.v[0]},1};}
    else {p->phase=CLEAN;p->written=p->queued;}
    struct event *e=event(2,p);if(e) {e->written=p->written;e->phase=p->phase;e->code=*code;}return true;
}
static bool terminal(uint64_t h,enum phase phase,unsigned which,uint64_t *code) {
    *code=63;
    struct instance *p=require(h,phase);if(!p)return false;
    if(p->calls) {w.bad=true;return false;}
    if(phase==DIRTY) {p->discarded.n=p->queued.n-p->written.n;for(unsigned i=0;i<p->discarded.n;++i)p->discarded.v[i]=p->queued.v[p->written.n+i];}
    if(phase==UNCERTAIN)p->released=p->queued;
    bool ok=!(h==101 && phase==UNCERTAIN && w.script>=4);*code=ok?0:7;
    p->terminal=which;p->calls++;p->phase=DEAD;
    struct event *e=event(3+which,p);if(e) {e->phase=phase;e->discarded=p->discarded;e->released=p->released;e->ok=ok;e->code=*code;}return ok;
}
bool wp_close(uint64_t h,uint64_t *code) {return terminal(h,CLEAN,0,code);}
bool wp_discard(uint64_t h,uint64_t *code) {return terminal(h,DIRTY,1,code);}
bool wp_release_unknown(uint64_t h,uint64_t *code) {return terminal(h,UNCERTAIN,2,code);}
static void bytes(struct bytes b) {putchar('[');for(unsigned i=0;i<b.n;++i)printf("%s%"PRIu64,i?",":"",b.v[i]);putchar(']');}
void wp_report(void) {
    static const char *names[]={"open","queue","flush","close","discard","release"};
    printf("{\"events\":[");
    for(unsigned i=0;i<w.n;++i) {struct event *e=&w.events[i];if(i)putchar(',');printf("[\"%s\",",names[e->kind]);
        if(e->kind==0)printf("%u,%"PRIu64",\"%s\",true,0",e->index,e->handle,phase_name(e->phase));
        else if(e->kind==1)printf("%"PRIu64",%"PRIu64",%"PRIu64",%s,%"PRIu64",\"%s\"",e->handle,e->a,e->b,e->ok?"true":"false",e->code,phase_name(e->phase));
        else if(e->kind==2) {printf("%"PRIu64",",e->handle);bytes(e->written);printf(",\"%s\",%"PRIu64,phase_name(e->phase),e->code);}
        else {printf("%"PRIu64",\"%s\",",e->handle,phase_name(e->phase));bytes(e->discarded);putchar(',');bytes(e->released);printf(",%s,%"PRIu64,e->ok?"true":"false",e->code);}
        putchar(']');
    }
    printf("],\"instances\":[");
    for(unsigned i=0;i<w.opened;++i) {struct instance *p=&w.instances[i];if(i)putchar(',');
        printf("{\"handle\":%"PRIu64",\"dead\":%s,\"written\":",p->handle,p->phase==DEAD?"true":"false");bytes(p->written);
        printf(",\"discarded\":");bytes(p->discarded);printf(",\"released\":");bytes(p->released);
        printf(",\"terminal\":\"%s\",\"terminal_calls\":%u}",p->calls?names[3+p->terminal]:"NONE",p->calls);
    }printf("]}");
}
bool wp_end(void) {if(w.bad)return false;for(unsigned i=0;i<w.opened;++i)if(w.instances[i].phase!=DEAD || w.instances[i].calls!=1)return false;return true;}
