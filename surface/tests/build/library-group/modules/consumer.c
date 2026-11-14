#include <stdint.h>
#include "vive_square.h"
#include "vive_advance.h"
#define CHECK(x) do {if (!(x)) return __LINE__;} while(0)
int main(void) {
  struct vive_square_result s=vive_square(0);CHECK(s.ok && s.out_v0==0);
  s=vive_square(6);CHECK(s.ok && s.out_v0==36);
  s=vive_square(21);CHECK(!s.ok);
  struct vive_advance_result a=vive_advance(17);CHECK(a.ok && a.out_v0==20);
  a=vive_advance(18);CHECK(!a.ok);
  a=vive_advance(21);CHECK(!a.ok);
  return 0;
}
