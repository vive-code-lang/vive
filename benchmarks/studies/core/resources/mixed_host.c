#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <pthread.h>
static void *alloc_marker(size_t n);
static void *alloc_store(void *old,size_t n);
static void release(void *p);
#define VV_MALLOC alloc_marker
#define VV_REALLOC alloc_store
#define VV_FREE release
#include PROGRAM
typedef vv_type_6 Node;
typedef union metadata {
    max_align_t align;
    struct { size_t id; vv_owner *marker; bool is_marker; } m;
} Metadata;
static size_t allocations, frees, markers, nodes;
static bool releasing, trace;
static void *allocate(size_t n, bool is_marker) {
    assert(!releasing && n);
    Metadata *m = malloc(sizeof *m + n); assert(m);
    m->m.id = ++allocations; m->m.marker = NULL; m->m.is_marker = is_marker;
    memset(m + 1, 0xa5, n);
    return m + 1;
}
static void *alloc_marker(size_t n) { return allocate(n,true); }
static void *alloc_store(void *old,size_t n) { assert(!old); return allocate(n,false); }
static void release(void *p) {
    if (!p) return;
    assert(releasing);
    Metadata *m = (Metadata *)p - 1;
    if (m->m.is_marker) {
        assert(m->m.marker && m->m.marker->data == p && m->m.marker->len == 1);
        ++markers;
        if (!trace) assert(*(uint64_t *)p == nodes - markers);
        if (trace) printf("marker %llu\n",(unsigned long long)*(uint64_t *)p);
    }
    if (trace) printf("free %zu\n",m->m.id);
    ++frees; free(m);
}
static void init(Node *p) {
    memset(p,0,sizeof *p);
    uint64_t marker = nodes++;
    assert(vv_owner_from(&p->f0,&marker,1));
    ((Metadata *)p->f0.data - 1)->m.marker = &p->f0;
}
static void bush(Node *p,unsigned depth,unsigned variant) {
    init(p); if (!depth) return;
    unsigned shape = (variant + depth) % 4;
    vv_slots *s = &p->f1.f0; vv_buffer *b = &p->f2; vv_compact *c = &p->f3;
    assert(vv_slots_init(s,6,sizeof(Node)));
    assert(vv_buffer_init(b,2,sizeof(Node)));
    assert(vv_buffer_init(&c->storage,5,sizeof(Node)));
    if (shape != 1) {
        vv_slots_occupy(s,1); bush((Node *)s->data+1,depth-1,variant+1);
        vv_slots_occupy(s,5); bush((Node *)s->data+5,depth-1,variant+3);
    }
    if (shape != 2) {
        b->len=2;
        for (size_t i=0;i<2;++i) bush((Node *)b->data+i,depth-1,variant+i+2);
    }
    if (shape != 3) {
        c->storage.len=5; c->read=3; c->kept=shape?1:0;
        if(c->kept) bush(c->storage.data,depth-1,variant);
        for (size_t i=3;i<5;++i) bush((Node *)c->storage.data+i,depth-1,variant+i);
    }
}
static void chain(Node *p,unsigned depth) {
    for(unsigned i=0;;++i) {
        init(p); if(i==depth) return;
        switch(i%3) {
        case 0: assert(vv_slots_init(&p->f1.f0,2,sizeof(Node)));
            vv_slots_occupy(&p->f1.f0,1); p=(Node *)p->f1.f0.data+1; break;
        case 1: assert(vv_buffer_init(&p->f2,1,sizeof(Node)));
            p->f2.len=1; p=p->f2.data; break;
        default: assert(vv_buffer_init(&p->f3.storage,2,sizeof(Node)));
            p->f3.storage.len=2; p->f3.read=1; p=(Node *)p->f3.storage.data+1; break;
        }
    }
}
static void *dispose(void *root) { vv_drop_6(root); return NULL; }
int main(int argc,char **argv) {
    assert(argc==2);
    unsigned depth = strtoul(argv[1],NULL,10); trace = depth == 0;
    for(unsigned round=0; round<(trace?12u:1u); ++round) {
        Node root; allocations=frees=markers=nodes=0;
        if (trace) bush(&root,4,round); else chain(&root,depth);
        pthread_attr_t a; pthread_t t;
        assert(!pthread_attr_init(&a) && !pthread_attr_setstacksize(&a,128*1024));
        releasing=true; assert(!pthread_create(&t,&a,dispose,&root)); assert(!pthread_join(t,NULL));
        releasing=false; assert(!pthread_attr_destroy(&a));
        assert(allocations == frees && nodes == markers);
        printf("round %u nodes %zu allocated %zu freed %zu stable-markers %zu\n",round,nodes,allocations,frees,markers);
    }
}
