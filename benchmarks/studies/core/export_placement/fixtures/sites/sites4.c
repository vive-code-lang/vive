#include "checked.h"
typedef struct { int32_t a[367], b[367], c[367], n[367]; } State;
__attribute__((noinline)) int site_0(State *s, unsigned q, unsigned err) {
 uint64_t value; if (!vive_jls_regular((uint8_t*)s->a,sizeof s->a,(uint8_t*)s->b,sizeof s->b,(uint8_t*)s->c,sizeof s->c,(uint8_t*)s->n,sizeof s->n,q+0u,64,1,err+0u,0,&value)) return -65536; return (int32_t)value; }
__attribute__((noinline)) int site_1(State *s, unsigned q, unsigned err) {
 uint64_t value; if (!vive_jls_regular((uint8_t*)s->a,sizeof s->a,(uint8_t*)s->b,sizeof s->b,(uint8_t*)s->c,sizeof s->c,(uint8_t*)s->n,sizeof s->n,q+1u,64,1,err+1u,0,&value)) return -65536; return (int32_t)value; }
__attribute__((noinline)) int site_2(State *s, unsigned q, unsigned err) {
 uint64_t value; if (!vive_jls_regular((uint8_t*)s->a,sizeof s->a,(uint8_t*)s->b,sizeof s->b,(uint8_t*)s->c,sizeof s->c,(uint8_t*)s->n,sizeof s->n,q+2u,64,1,err+2u,0,&value)) return -65536; return (int32_t)value; }
__attribute__((noinline)) int site_3(State *s, unsigned q, unsigned err) {
 uint64_t value; if (!vive_jls_regular((uint8_t*)s->a,sizeof s->a,(uint8_t*)s->b,sizeof s->b,(uint8_t*)s->c,sizeof s->c,(uint8_t*)s->n,sizeof s->n,q+3u,64,1,err+3u,0,&value)) return -65536; return (int32_t)value; }
