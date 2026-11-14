#include "vive_run.h"
#include "vive_raw.h"
#define CHECK(x) do {if (!(x)) return __LINE__;} while(0)
int main(void) {
  struct vive_run_result n=vive_run(0);CHECK(n.ok && n.out_v0==42);
  n=vive_run(1);CHECK(n.ok && n.out_v0==44);
  n=vive_run(30);CHECK(!n.ok);
  n=vive_run(101);CHECK(!n.ok);
  struct vive_raw_result r=vive_raw(0);CHECK(r.ok && r.out_v0==0 && r.out_v1==42);
  r=vive_raw(1);CHECK(r.ok && r.out_v0==0 && r.out_v1==44);
  r=vive_raw(30);CHECK(!r.ok);
  r=vive_raw(101);CHECK(!r.ok);
  return 0;
}
