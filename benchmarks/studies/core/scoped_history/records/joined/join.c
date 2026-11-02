#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include <pthread.h>
#include <stdlib.h>
struct lane { const uint8_t *view; size_t n; uint64_t *x; uint64_t bound; bool ok; };
static bool eval(const uint8_t *p,size_t n,uint64_t *x,uint64_t bound) {
    if (*x < bound && n) { *x=p[0]; return true; }
    *x ^= 37; return false;
}
static void *run(void *raw) {
    struct lane *s=raw;
    if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL)) abort();
    s->ok=eval(s->view,s->n,s->x,s->bound);
    return NULL;
}
uint64_t hand_join(const uint8_t *left,size_t n,const uint8_t *right,size_t m,uint64_t *x,uint64_t *y) {
    struct lane s={left,n,x,116,false}; pthread_t thread;
    if (pthread_create(&thread,NULL,run,&s)) return 255;
    bool right_ok=eval(right,m,y,144);
    if (pthread_join(thread,NULL)) abort();
    return (uint64_t)s.ok+2*(uint64_t)right_ok;
}
