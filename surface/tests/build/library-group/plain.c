#include <stdint.h>
#include <string.h>
#include "vive_increase.h"
#include "vive_flip.h"
#include "vive_choose.h"
#include "vive_at.h"
#define CHECK(x) do {if (!(x)) return __LINE__;} while(0)
int main(void) {
  struct vive_increase_result n=vive_increase(0);
  CHECK(n.ok && n.out_v0==3);
  n=vive_increase(17);CHECK(n.ok && n.out_v0==20);
  n=vive_increase(18);CHECK(!n.ok);
  n=vive_increase(21);CHECK(!n.ok);

  struct vive_flip_result b=vive_flip(0);CHECK(b.ok && b.out_v0==1);
  b=vive_flip(1);CHECK(b.ok && b.out_v0==0);
  b=vive_flip(2);CHECK(!b.ok);

  struct vive_choose_result r=vive_choose(0);
  CHECK(r.ok && r.out_v0==1 && r.out_v1==0);
  r=vive_choose(1);CHECK(r.ok && r.out_v0==1 && r.out_v1==2);
  r=vive_choose(7);CHECK(r.ok && r.out_v0==0 && r.out_v1==7);
  r=vive_choose(21);CHECK(!r.ok);

  uint8_t data[]={100,7,254,101}, before[4];memcpy(before,data,sizeof data);
  struct vive_at_result a=vive_at(data+1,2,0);CHECK(a.ok && a.out_v0==7);
  a=vive_at(data+1,2,1);CHECK(a.ok && a.out_v0==254);
  a=vive_at(data+1,2,2);CHECK(!a.ok);
  a=vive_at(data+1,2,21);CHECK(!a.ok);
  a=vive_at(0,0,0);CHECK(!a.ok);
  CHECK(memcmp(data,before,sizeof data)==0);
  return 0;
}
