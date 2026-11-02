#include "checked.h"
typedef struct { int32_t a[367], b[367], c[367], n[367]; } State;
int other(State *s, unsigned q, unsigned reset) {
 return vive_jls_downscale((uint8_t*)s->a,sizeof s->a,(uint8_t*)s->b,sizeof s->b,(uint8_t*)s->n,sizeof s->n,q,reset,0); }
